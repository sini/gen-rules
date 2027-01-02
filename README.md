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
- an open pattern receives the context restricted to the framework's declared coordinates;
- `{ }:` receives `{ }`, and so does a rule body written `{ ... }:`.

Telling `{ }:` from `{ ... }:` and `x:` is gen-prelude's `patternOf` (read in `lib/walk.nix`
`patternOf`), because `functionArgs` is `{ }` for all three. That reader holds gen's one
`builtins.toXML` call, and gen-prelude's README documents the alternative, option (c), beside it.
This library calls `toXML`
nowhere (`ci/tests/purity.nix`).

**A published header.** At a rule position a function is a function, its header written or published:
`{ __functor; __functionArgs; }`, as nixpkgs' `setFunctionArgs` and the wrappers that keep a header make it, is
lowered as the same function written. The header is its author's word. The rule is handed the published names and
no others, so an optional name that the header leaves out is never handed on and takes the lambda's default. A
header the lambda cannot be called by is refused by name when its rule is read: one that leaves out a required
name or calls it optional, and one that names what a closed lambda does not take. `{ }` published over a bare
`args:` is that function's own header, the whole context. A record that also carries `ctor`, `over` or `body`, such
as a function built from a registry, is gen-program's clause first and is carried as written.

Finding one rule reads no other's header, so one that throws costs its own rule only. That holds for a set and for
a path of a raw type. In a path typed `listOf`, gen-merge reads each element, and a header that throws or is
refused costs the whole list, by name. A set of rules with an entry `__functor` is one rule itself, and its other
entries are not rules.

**A body that takes nothing.** A registration's identifier holds `reads`, the names the header takes, or
`null` for a closure that may read its whole context. A rule body written `{ ... }:` binds nothing, so its
identifier says `[ ]`, as that of `{ }:` does: what it gives rests on no name of its context, and stays the
same firing when the context gains a name. `args:` and `args@{ ... }:` bind the whole context and say `null`.

An aspect written `{ ... }:` says `null` as well, and has an instance for each way it is reached. That is
meant: what such an aspect includes by name belongs to whoever asked for the aspect, and only the instance
says who that was. This reading of headers needs gen-prelude from commit `bd1a1a36`; with an older one every
open header aborts.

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
nothing supplies. Where the definition writes no `includes` of its own it carries `writtenAlone` as well, so that it
counts as no list among the definitions that do. A function at an include position returns an aspect, so put a reference in
`{ includes = [ ref ]; }`. On a nested open pattern, the door also records the names the function can see
in `__openDomain`: the intersection of `declared` and `nodeKinds` when both restrict the call. Without
either restriction the mark is absent and the function sees the whole context. The mark travels on
the generated guard only. It changes neither the nested identifier nor the returned field.
A function reading none (an open pattern, `_:`, or formals that are all module arguments or undeclared
defaulted ones) is a class module: the module slot, carried unchanged, and its arguments are the class
module system's, so an open pattern is never handed a coordinate. At a rule position, a closure becomes a
door rule carrying its declared contract (`emits`, `binds`, `suppresses`, and optionally
`terminals`). Nothing is applied: a top-level module function is wrapped by its formals and applied
later by gen-merge.

A module function at an aspect position is a definition of that aspect. Two definitions of one aspect
that write different `description`s, two plain sets as much as a module function beside a context
closure, are served until `description` is read, and refused by name there; write it once, or `mkForce`
one.

What a module function returns is a module: `imports`, `require` and the other module keys stand beside
settings, and `mkIf` and `mkMerge` may stand round all of it. These results are refused by name
(`ci/tests/module-function-result.nix`):

- An override (`mkForce`, `mkDefault`, `mkOverride`) round a whole configuration, where it wins. Write the
  priority at each key. So is one round a set with `imports`, `require`, `options`, `disabledModules` or `config`.
- `mkBefore`, `mkAfter` or `mkOrder` round a whole configuration, or round a guard, a function or another
  value, which orders no list.
- A function of the coordinates, at a class key, in `includes` or at a nested name (but not at an option whose type
  holds no aspect), in a result where a key of a
  module stands beside settings or that `require` brings. Write what it returns as a definition of its own,
  `{ host, ... }: { … }`.
- A function, a path, or another value that is no attribute set. For a file, return
  `{ imports = [ ./file.nix ]; }`. The path is a change: before, the loader imported such a file, which
  neither gen-merge alone nor nixpkgs does.
- A `require` or an `imports` that is no list.
- In what such a result brings, `imports` or another key of a module under `mkIf`, in an `mkMerge` or in `config`,
  where it is a setting. Write it in a module of its own, beside the one that holds the settings.

Open: a closure at a class key of such a result, under an override round all of it, is ranked among the lists
of `includes` and not at its class key, so it may be refused, or stand or fall without a word.

**The door** returns `{ right = { output; scope; }; }` or a refusal value
`{ left = { code; witness; }; }`. It never throws. These are the refusal codes:

| code                         | when                                                                                                                                                                                                             |
| ---------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `not-a-registration`         | the id is not refId's whole encoding (checked by length, then by grammar, before any decode)                                                                                                                     |
| `unregistered`               | the id is well-formed, but nothing is registered under its root                                                                                                                                                  |
| `source-rebound`             | a nested closure meets a coordinate from a different source than the one it was written for; a rule and a callback are held to every level above them                                                            |
| `required-coordinate-absent` | the door was called without a required formal                                                                                                                                                                    |
| `guard-codomain`             | a guard closure's output holds a function outside a class key or an aspect position, or a derivation at an aspect position                                                                                       |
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
door indexes each fired root that declares at least one slot, once per door, by the sources the root
receives (for a body `{ ... }:`, by those of every declared coordinate), so a planned terminal is answered
from that firing's own result without re-applying the rule. A row answers every call whose received sources match it, provided every received coordinate present in `context` carries a `sources` entry: the door itself leaves any row or call with an unsourced present received coordinate unplanned (without forcing `context` values), while the framework's obligation remains that equal received sources carry equal received context — a source that names one value while `context` holds another is still answered with the row's firing. A call to a root id that carries `args` is computed as on the door with no plan.
A root with no slots is not indexed. A row whose key cannot be formed, a terminal outside the
plan, a nested rule asked for without its closure, and a door with no plan all take the positional path, which re-applies each level of the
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
  register in that aspect's table. That table stands one step below its option, so the graph, which asks whether an
  aspect stands there, searches nothing of what the function returned: a definition under a condition that is off,
  and the class of a nested aspect, are opened by who reads them (`ci/tests/what-is-off-is-not-opened.nix`). The
  root table holds, for each aspect and each rule path a module
  defines, one table of the loader's records by id (a rule with a published header by its own site), and one entry per aspect collection. Its names are
  the places' sites, never the ids, so listing it reads no aspect (`registrations` lists the ids, and
  reads every one). Only the loader writes it: a record written there by hand under its identifier, or
  under a site it does not name, is refused by name. The door reads a closure's table along the closure's
  own position, so firing one closure forces no other member of its aspect collection, and a member that
  throws hides only its own closures. That holds between members only: a nested aspect's closures stand in
  its member's table, so one that throws hides every closure of that member. A load-time closure, whose
  record the root holds, reads only the tables its site names. Records found under one id unite by `==`,
  and differing ones are refused by name (`duplicate-registration`), except two written into one table
  (a site of the root table, or one aspect's own), which gen-merge refuses first, as conflicting definitions. A loader over aspect positions without
  the mount is refused by name (`ci/tests/s1.nix`).
- **It does not serve a closure written in the result of a module function that a closure returned.**
  The door holds neither the module arguments that closure is created under nor a table to register
  it in, so it is refused by name when the module system applies the function. A result holding no
  closure is served (`ci/tests/module-fn-shapes.nix`).
- **It does not lift a class-key closure under an override or order wrapper at that key** (`mkForce`,
  `mkBefore`, …). The lift moves the definition into `includes`, so no placement keeps the rank it was written
  with; it is refused by name. For a priority, write the definition itself as a function of the coordinates,
  outside any module function: `{ host, ... }: { nixos = mkDefault { … }; }`. A closure under `mkIf` or `mkMerge`, at that key or at any other position
  the lowering walks, is lowered as the same closure unwrapped (`ci/tests/wrapped.nix`).
- **It does not read a defaulted formal as a coordinate unless a declared set names it.** Under
  `declared = null` a class-key `{ config, foo ? "d", ... }:` is a class module, and the target's
  `_module.args.foo` is the value it reads; `{ host ? null, ... }:` there is looked up by the module
  system, which refuses an argument it does not define (`ci/tests/class-key-coordinates.nix`).
- **It lowers only pure published wrappers at load time, not `__functor` aspects in general.** A
  record carrying `__functor` and valid Boolean `__functionArgs` alone (as `lib.setFunctionArgs`
  builds) is lowered at load-time aspect positions like a lambda; any `__functor` record with extra
  aspect fields (the framework's vocabulary) or returned inside a strict door output keeps its
  existing unlowered/refused treatment. At a rule position it is a function with a published header.
- **It runs no head analysis.** The refusal for an over-approximated door rule (`null` binds or
  suppresses) belongs to the first analysis that reads heads, and no such analysis exists.
- **It solves nothing.** The patterns emit declarations; gen-program builds the program and
  gen-scope solves it.
- **It does not search a derivation for closures.** A derivation holds itself, so the search would not
  end. It is a set holding `outPath` and `drvPath` (asked by name, never read) whose `type` is
  `"derivation"`; a set written by hand with all three says in every way that it is one, and a closure in
  it is not lowered. Where a closure's output holds one at an aspect position it is refused by name
  (`guard-codomain`); a package goes into a class's content, `meta` or a declared data key, and is handed
  on whole (`ci/tests/derivation.nix`).
- **It does not search an option whose declared type can't contain an aspect**: a text, a number, a list of them and
  the others of gen-aspects' `plainOptions`. What is written there is handed on as it stands, so a text that aborts is
  for who reads it. A function there is refused by the option's type, where the option is read and not before, beside
  `imports` in a module function's result too (`ci/tests/plain-options.nix`).
- **It opens a class that is off at its own key.** `{ nixos = mkIf false (…); }` in what a module function returned is
  opened for who uses the aspect, since a function there would stand in its `includes`. Put the condition round the
  definition: `mkIf false { nixos = …; }`.
- **It does not bound the search over other sets that hold themselves.** The smallest such program is
  `{ config, ... }: { x = let y = { again = y; }; in y; }` at an aspect position, which ends in Nix's
  `stack overflow`. The result of `lib.toDerivation` is one of them: it holds itself and has no `drvPath`.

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

## Typed relational programs

- `kindRelation kind`, `refRelation kind field`, `revRelation kind field`: opaque tagged relation
  constructors over a `gen-schema` kind value (`kind.refs` determines `scalar`, `listOf`/`setOf`,
  or `attrsOf` reference extraction).
- `typedRelationalProgram { registries; relations; rules; complete; prior; facts ?; interpretation ?; extraDeclarations ?; aggregate ?; }`:
  with `prior`, `registries` names only new registries (re-passing a `prior` registry is refused by
  name; in a later pass, read a referenced entity through its relation, not through a field on the
  entry). Validates all closed keys, selector ASTs (`gen-select`), guard operands/operators (`null`
  operands evaluate to `false` for all operators; across distinct Nix types `=` is `false` and `!=`
  is `true`, and an order operator is refused),
  `prior` invariants, and `aggregate` groups upfront before lowering to `genProgram.relationalProgram`
  and `genProgram.aggregate`. `aggregate` groups carry no kind (any registered entity `id_hash`, or
  any group name with tuples, is valid; display names of registered entities are refused). Exposes
  `{ program; model; declarations; declaredCandidates; domains; signatures; interpretation; atom; aggregate; solved; }`,
  where `atom` refuses undeclared relations, wrong arities, and unregistered entities.
- **Scaling note**: a multi-variable guard whose variables are joined by positive input literals in
  `pos` (`refRelation`/`revRelation`/`facts`) is `O(n)`; two literals that share no variable form
  a product by nature, and a guard over a derived link in the same pass tables over the product of
  the variables' registries (derive the link in `prior` and guard it in the second pass for `O(n)`).
