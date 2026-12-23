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
- `{ }:` receives `{ }`.

Telling `{ }:` from `{ ... }:` and `x:` is gen-prelude's `patternOf` (read in `lib/walk.nix`
`patternOf`), because `functionArgs` is `{ }` for all three. That reader holds gen's one
`builtins.toXML` call, and gen-prelude's README documents the alternative, option (c), beside it.
This library calls `toXML`
nowhere (`ci/tests/purity.nix`).

## What it does

| intent                                   | export                                                                                            |
| ---------------------------------------- | ------------------------------------------------------------------------------------------------- |
| lower closures at the framework's loader | `defunctionalize { cnf; declared ? null; key; lambdasPath; aspectPaths ? [ ]; rulePaths ? [ ]; }` |
| declare the registration table           | `lambdas`, an option the framework mounts at `lambdasPath`                                        |
| mount the table inside each aspect       | `lambdasMount name`, a module the framework puts in `cnf.aspectModules`                           |
| enumerate every registration (a read)    | `registrations lambdas`, the ids once each; forces every aspect, so never the door's path         |
| build the door                           | `mkApply { lambdas; cnf; declared ? null; nodeKinds ? null; }`                                    |
| write a conditional edge                 | `conditionalEdge { head; when; unless; relata; label ? null; }`                                   |
| write an abnormality                     | `abnormality { head; when; relata; }`                                                             |

**The lowering** is lazy and structure-preserving. At an aspect position, a context closure becomes a
door node `guard <cond> (ref r)`, where `<cond>` is `has` over the required formals, or `always` for an
open pattern. At a class key, a function is classified by the coordinates its pattern reads: its
required formals outside `cnf.moduleArgs`, and its defaulted ones outside them that the declared set
names. A function reading coordinates is a closure and is lifted into `includes`; its condition is
`has` over the required ones, and a defaulted one the context lacks takes its default. A function
reading none (an open pattern, `_:`, or formals that are all module arguments or undeclared
defaulted ones) is a class module: the module slot, carried unchanged, and its arguments are the class
module system's, so an open pattern is never handed a coordinate. The lifted node stands first in
`includes`, at the aspect's own position, ahead of the aspect's own elements, as the static class
value it replaces would be delivered; so in an aspect that carries a lift, its own unnamed include
elements are keyed one index later per lift (their key is their declaration address), and no other
aspect's are. Fired, the node's class value is the closure applied to its coordinates, with no
`imports` envelope, so gen-aspects' instance mint presents it at a static class value's depth. It is a
module function by the arguments it forwards: a closed pattern's module formals, or, for an open one,
`config` and `options` beside them; a closed coordinate-only closure forwards none, and its class
value is its result. At a rule position, a closure becomes a
door rule carrying its declared contract (`emits`, `binds`, `suppresses`). Nothing is applied: a
top-level module function is wrapped by its formals and applied later by gen-merge.

**The door** returns `{ right = { output; scope; }; }` or a refusal value
`{ left = { code; witness; }; }`. It never throws. These are the refusal codes:

| code                         | when                                                                                         |
| ---------------------------- | -------------------------------------------------------------------------------------------- |
| `not-a-registration`         | the id is not refId's whole encoding (checked by length, then by grammar, before any decode) |
| `unregistered`               | the id is well-formed, but nothing is registered under its root                              |
| `source-rebound`             | a nested closure meets a coordinate from a different source than the one it was written for  |
| `required-coordinate-absent` | the door was called without a required formal                                                |
| `guard-codomain`             | a guard closure's output holds a function outside a class key or an aspect position          |
| `rule-codomain`              | a rule closure's output is not a list of declarations gen-program's rows know                |
| `codomain-breach`            | a fired declaration falls outside the declared `emits`/`binds`/`suppresses`                  |

A `null` contract field is the over-approximation and admits every name of that field. A closure
found inside an output becomes a nested door node, and its identifier records the outer closure and
the sources of the coordinates it received.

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
  register in that aspect's table. The root table holds the loader's records by id and one entry per
  aspect collection, and the door reads a closure's table along the closure's own position, so firing
  one closure forces no other aspect's include condition; a load-time closure, whose record the root
  holds, reads only the tables its site names. Records found under one id unite by `==`, and differing
  ones are refused by name (`duplicate-registration`). A loader over aspect positions without the
  mount is refused by name (`ci/tests/s1.nix`).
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
