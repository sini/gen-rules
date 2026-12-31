# gen-rules

The one place in gen where a closure is applied. A framework's loader runs `defunctionalize` over
every module it admits, which turns each closure written at an aspect or rule position into a
first-order door node or door rule whose body is `ref r`, and registers the closure under `r`. The
door, `mkApply`, applies a registered closure to the context it is given, checks the output against
the codomain declared at registration, and hands onward data only. The catalogue holds the rule
patterns, which emit gen-program declarations and evaluate nothing.

## Why it exists

gen-aspects and gen-program hold terms only: a guard is a condition term and a body term, and a rule
body is a term. A framework's users still write closures (`{ thimble, ... }: { … }`), and those
closures have to cross into a first-order world somewhere. Without one crossing, every library that
meets a closure grows its own way of applying it, and nothing checks what comes back.

This library is that crossing, as Reynolds (1972, §6) describes defunctionalization: each closure
becomes a record tagged by its lambda, and one `apply` function interprets the records. The closure
is applied once, at the door, against exactly what its pattern reads:

- a formals pattern receives its formals;
- an open pattern that binds its argument (`args:`, `args@{ ... }:`) receives the context restricted to
  the framework's declared coordinates;
- `{ }:` and `{ ... }:` receive `{ }`: neither binds anything it could read.

Telling `{ }:` from `{ ... }:` and `x:` is gen-prelude's `patternOf` (read in `lib/walk.nix`
`patternOf`), because `functionArgs` is `{ }` for all three. That reader holds gen's one
`builtins.toXML` call, and gen-prelude's README documents the alternative, option (c), beside it.
This library calls `toXML`
nowhere (`ci/tests/purity.nix`).

**What the header promises.** A registration's identifier holds `reads`, the names its header takes:
`[ ]` for `{ }:` and `{ ... }:`, and `null` for a header that binds its whole argument and may read all of
it. So the header of an aspect decides how many instances the scopes that list it have together:

| header                         | three scopes, each with a thimble of its own, list the aspect |
| ------------------------------ | ------------------------------------------------------------- |
| `{ ... }:`, `{ }:`             | one instance, shared by all three                             |
| `{ thimble, ... }:`            | three, one for each thimble                                   |
| `args:`, `args@{ ... }:`       | three, one for each scope, whatever the body reads            |
| a function inside a `{ ... }:` | what its own header says; it still gets its own scope's names |

gen-aspects applies each instance once, so a body under `{ ... }:` runs once for all scopes. Write that
header to say that the body is the same everywhere. Do not count applications to learn how many scopes
list an aspect: ask the instance relation. To have an instance for each scope, take the name that tells
the scopes apart, or bind the argument.

A function in the list or at a class key of a shared body is an instance of its own. A function at any
other key (`{ ... }: { sub = { thimble, ... }: …; }`) is one field of the one shared entry, as under
`{ }:`. If scopes read that field and supply `thimble` from different sources, gen-aspects refuses the
read by name. Take `thimble` in the outer header, or bind its argument, to give each scope a field of its
own.

A function or a guard that is the whole of what a shared body returns
(`{ ... }: mkIf true ({ thimble, ... }: …)`) is refused by name, as under `{ }:`: take the name in the outer
header, or put the function in `includes`.

One scope that reaches a shared aspect twice, say through a function that stands there once for each of two
bobbins, gets its content once, as it gets that of an aspect that is no function. To get it once for each
bobbin, name the bobbin in the header.

This needs gen-prelude from commit `bd1a1a36` and gen-aspects from commit `4d7f5942`. With an older
gen-prelude every open header aborts; with an older gen-aspects a function at a key silently gives every
scope the first one's value.

At a rule position the identifier says the same, but the body is applied at every firing.

## What it does

| intent                                   | export                                                                                            |
| ---------------------------------------- | ------------------------------------------------------------------------------------------------- |
| lower closures at the framework's loader | `defunctionalize { cnf; declared ? null; key; lambdasPath; aspectPaths ? [ ]; rulePaths ? [ ]; }` |
| declare the registration table           | `lambdas`, an option the framework mounts at `lambdasPath`: site, then id, then record            |
| mount the table inside each aspect       | `lambdasMount name`, a module the framework puts in `cnf.aspectModules`                           |
| enumerate every registration (a read)    | `registrations lambdas`, the ids once each; forces every aspect, so never the door's path         |
| build the door                           | `mkApply { lambdas; cnf; declared ? null; nodeKinds ? null; plan ? null; }`                       |
| read a contract's terminal slots         | `terminalSlots contract`, the validated, deduplicated and sorted `terminals`, or a refusal        |
| write a conditional edge                 | `conditionalEdge { head; when; unless; relata; label ? null; }`                                   |
| write an abnormality                     | `abnormality { head; when; relata; }`                                                             |

**The lowering** is lazy and structure-preserving. At an aspect position, a context closure becomes a
door node `guard <cond> (ref r)`, where `<cond>` is `has` over the required formals, or `always` for an
open pattern. At a class key, a function is classified by the coordinates its pattern reads: its
required formals outside `cnf.moduleArgs`, and its defaulted ones outside them that the declared set
names. A function reading coordinates is a closure and is lifted into `includes`; its condition is
`has` over the required ones, and a defaulted one the context lacks takes its default. The lifted node
carries `writtenAtClassKey = "<class>"`, inert data that tells it from the node of a function written in
`includes`, so gen-aspects can refuse, by class key and argument, one inside an instance whose argument
nothing supplies. On a nested open pattern, the door also records the names the function can see
in `__openDomain`: the intersection of `declared` and `nodeKinds` when both restrict the call. Without
either restriction the mark is absent and the function sees the whole context. The mark travels on
the generated guard only. It changes neither the nested identifier nor the returned field.
A function reading none (an open pattern, `_:`, or formals that are all module arguments or undeclared
defaulted ones) is a class module: the module slot, carried unchanged, and its arguments are the class
module system's, so an open pattern is never handed a coordinate. At a rule position, a closure becomes a
door rule carrying its declared contract (`emits`, `binds`, `suppresses`, and optionally
`terminals`). Nothing is applied: a top-level module function is wrapped by its formals and applied
later by gen-merge.

**The door** returns `{ right = { output; scope; }; }` or a refusal value
`{ left = { code; witness; }; }`. It never throws. These are the refusal codes:

| code                         | when                                                                                                                                                                                                             |
| ---------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `not-a-registration`         | the id is not refId's whole encoding (checked by length, then by grammar, before any decode)                                                                                                                     |
| `unregistered`               | the id is well-formed, but nothing is registered under its root                                                                                                                                                  |
| `source-rebound`             | a nested closure meets a coordinate from a different source than the one it was written for                                                                                                                      |
| `required-coordinate-absent` | the door was called without a required formal                                                                                                                                                                    |
| `guard-codomain`             | a guard closure's output holds a function outside a class key or an aspect position                                                                                                                              |
| `rule-codomain`              | a rule closure's output is not a list of declarations gen-program's rows know                                                                                                                                    |
| `codomain-breach`            | a fired declaration falls outside the declared `emits`/`binds`/`suppresses`                                                                                                                                      |
| `source-identity-malformed`  | a received source is outside refId's `<kind>:<sha256 hex>` and the firing carries a nested closure, or the firing holds a declaration of a ctor its contract declares a terminal slot for (presence is not read) |

A `null` contract field is the over-approximation and admits every name of that field. A closure
found inside an output becomes a nested door node, and its identifier records the outer closure and
the sources of the coordinates it received.

**The caller's contract.** Give every separately evaluated tree its own `key`, and join every such
tree's table into the one `mkApply` reads. If two evaluations share a `key` and only one table is
joined, that table's functions answer for both, and gen-rules cannot detect it.

**Terminal slots.** A rule contract's `terminals = [ { ctor; at; } ]` declares callback positions
in its fired declarations: for each declaration of constructor `ctor` that has a value at path `at`,
the door puts a nested id at that path and the callback stays in the door. The terminal that
realises the declaration calls `door { id; context; sources; args; }`, and the door applies the
callback to `args` the way Nix applies a function: an `a@{ x, ... }` or `args:` callback sees every
argument, and a closed pattern sees the arguments it names. The rule door's coordinate narrowing
does not apply here. Where Nix would abort the application, the door refuses by name instead:

| code                         | when                                                                             |
| ---------------------------- | -------------------------------------------------------------------------------- |
| `required-coordinate-absent` | the callback requires an argument `args` does not hold                           |
| `terminal-args-unexpected`   | a closed pattern, or `{ }:`, is given an argument it does not name               |
| `terminal-args-absent`       | a slot id is applied without `args`                                              |
| `terminal-not-callable`      | the declared slot holds something other than a function                          |
| `not-a-terminal-slot`        | `args` is given with an id that names no declared slot                           |
| `terminal-slot-malformed`    | a slot is not `{ ctor; at; }` with a known ctor and a non-empty path of names    |
| `terminal-slots-malformed`   | `terminals` is not a list                                                        |
| `terminal-slots-overlap`     | two slots of one ctor overlap by prefix, so one would replace the other's parent |

Slot presence is decided lazily, path by path. An absent path is left as written, and neither a
poisoned intermediate nor the callback is forced at the firing. **The declared positions are the
contract.** The rest of a fired declaration is carried as written, opaque and unforced. The door
neither lowers nor applies a function at an undeclared position, and nothing downstream promises to
accept one.

`plan = { body; at = [ { context; sources; } ]; }` is the value the framework fires. With it, the
door indexes each fired root that declares at least one slot, once per door, by the sources of the
names its pattern admits (every declared coordinate for an open one), so a planned terminal is answered
from that firing's own result without re-applying the rule. A row answers every call whose received sources match it: the framework's obligation is that
equal received sources carry equal received context, and a call that breaks it is answered with the
row's firing. A call to a root id that carries `args` is computed as on the door with no plan.
A root with no slots is not indexed. A row whose key cannot be formed, a terminal outside the
plan, and a door with no plan all take the positional path, which re-applies each level of the
nesting chain once. The index is private to the door, and no output carries it.

**The patterns** are Przymusinski's (1988, Example 9) pair. A `conditionalEdge` is
`head ← when, ¬unless`, and an `abnormality` is `unless ← trigger`. In the well-founded model an
edge whose condition holds is TRUE, an edge defeated by its abnormality is FALSE, and an edge whose
condition is absent is FALSE. `unless` is required; write `unless = null` for an edge that no
abnormality defeats.

## What it does not do, and does not claim

- **It checks nothing statically about a closure's body.** This is the stated price. The door checks
  each application's output, not the closure.
- **It does not enter a module function written at an aspect position at load.** The framework mounts
  the registration table inside gen-aspects' aspect submodule (`lambdasMount` in `cnf.aspectModules`,
  the one cnf handed to `mkAspectSchema`, `defunctionalize` and `mkApply`). The function is wrapped, and
  when gen-merge applies it, its result is lowered at the aspect it was written at and its closures
  register in that aspect's table. The root table holds, for each aspect and each rule path a module
  defines, one table of the loader's records by id, and one entry per aspect collection. Its names are
  the places' sites, never the ids, so listing it reads no aspect (`registrations` lists the ids, and
  reads every one). Only the loader writes it: a record written there by hand under its identifier, or
  under a site it does not name, is refused by name. The door reads a closure's table along the closure's
  own position, so firing one closure forces no other member of its aspect collection, and a member that
  throws hides only its own closures. That holds between members only: a nested aspect's closures stand in
  its member's table, so one that throws hides every closure of that member. A load-time closure, whose
  record the root holds, reads only the tables its site names. Records found under one id unite by `==`,
  and differing ones are refused by name (`duplicate-registration`), except two at one site of the root
  table, which gen-merge refuses first, as conflicting definitions. A loader over aspect positions without
  the mount is refused by name (`ci/tests/s1.nix`).
- **It does not serve a closure written in the result of a module function that a closure returned.**
  The door holds neither the module arguments that closure is created under nor a table to register
  it in, so it is refused by name when the module system applies the function. A result holding no
  closure is served (`ci/tests/module-fn-shapes.nix`).
- **It does not lift a class-key closure under an override or order wrapper** (`mkForce`, `mkBefore`,
  …). The lift moves the definition into `includes`, so no placement keeps the rank it was written
  with; it is refused by name. A closure under `mkIf` or `mkMerge`, at that key or at any other position
  the lowering walks, is lowered as the same closure unwrapped (`ci/tests/wrapped.nix`).
- **It does not read a defaulted formal as a coordinate unless a declared set names it.** Under
  `declared = null` a class-key `{ config, foo ? "d", ... }:` is a class module, and the target's
  `_module.args.foo` is the value it reads; `{ host ? null, ... }:` there is looked up by the module
  system, which refuses an argument it does not define (`ci/tests/class-key-coordinates.nix`).
- **It does not lower `__functor` aspects.** That form is the framework's vocabulary. A closure that
  returns one is refused by name.
- **It runs no head analysis.** The refusal for an over-approximated door rule (`null` binds or
  suppresses) belongs to the first analysis that reads heads, and no such analysis exists.
- **It solves nothing.** The patterns emit declarations; gen-program builds the program and
  gen-scope solves it.

## Running it

```sh
nix develop ./ci --command ci                # the suites, guarded against untracked cells
nix develop ./ci --command ci --tests-error  # the refusal messages
nix-unit --flake ./ci#tests 2>&1             # diagnostic: names each cell
```

`ci` refuses when anything under a declared read root is unknown to git. `git add` it, or move it.

## Naming

- `defunctionalize` and `mkApply` are Reynolds' terms: the transformation, and the one `apply`
  function that interprets its records.
- `lambdas` is the table `apply` interprets.
- `abnormality` is McCarthy's `ab`, as Przymusinski states it.
- `conditionalEdge` is the law's own term for the conditional inclusion it writes.
