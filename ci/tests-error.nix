# THE SECOND TEST OUTPUT — cells whose subject is an ERROR MESSAGE. THAT a construction refuses is a
# boolean and `tryEval` asserts it in the suites; WHICH refusal fired is a claim about the message,
# which `tryEval` discards. The batch asserter behind `checks.default` forces every `expr`
# UNCONDITIONALLY, so these live on `flake.testsError`, outside `./tests`:
#
#   nix-unit --flake ./ci#testsError
#
# ★★ `expectedError.msg` IS SEARCHED, NOT WHOLE-MATCHED, so every pattern is anchored at both ends
# and built by ESCAPING THE LITERAL TEXT.
#
# The door's refusals are VALUES (`{ left = { code; witness; }; }`) and are read by code in
# `./tests/door.nix`; the refusals here are the ones that throw: the loader's, at the position that
# holds the refused function, and the catalogue's, at the pattern's call.
{
  genRules,
  genAlgebra,
  genIdentity,
  genAspects,
  genProgram,
  genMerge,
  genPrelude,
  ...
}@args:
let
  w = import ./tests/_fixtures/world.nix args;
  inherit (w) R t framework;
  exactly = msg: "^" + genPrelude.escapeRegex msg + "$";
  node = modules: name: (framework { inherit modules; }).node name;
  # S1 arm (a): the framework that mounts the registration table in the aspect submodule.
  s1 = import ./tests/_fixtures/mounted.nix args;
  s1Fire =
    modules: context:
    let
      f = s1.framework { inherit modules; };
    in
    map (f.fire context) (s1.guardsIn f.r.config.aspects.main);
  firstLine = msg: "^" + genPrelude.escapeRegex msg;
  # A guard the door lowering places at an include position is named by gen-aspects at its
  # DECLARATION ADDRESS (`unnamedSite`, gen-merge's `declAt`), never at its merge position
  # (`[definition N-entry M]`), which under a module reorder names the other declaration.
  # `placedMain`: placed in `main.includes` by module `a:3`; `placedInModuleFn`: the class-key lift's
  # guard, placed in the result of `main`'s module function (its `imports` below `main`).
  placedMain = "main.includes.[\"a:3\",\"imports\",0,\"aspects\",\"main\",\"includes\",0]";
  placedInModuleFn = "main.includes.[\"a:3\",\"imports\",0,\"aspects\",\"main\",\"imports\",0,\"imports\",0,\"includes\",0]";
  # A closure `x` makes `main` a carrier; `plainThrow`'s include condition throws
  g5X = {
    key = "x";
    config.aspects.main = { thimble, ... }: { description = "G-${thimble}"; };
  };
  g5Y = {
    key = "y";
    config.aspects.main = { config, ... }: { includes = [ s1.inner ]; };
  };
  plainThrow = {
    key = "p";
    config.aspects.main.includes = genMerge.mkIf (throw "plain condition forced") [
      { description = "never"; }
    ];
  };
  # A closure's output fired at a context without `bobbin`, then applied downstream as an aspect
  # definition.
  s1Down =
    out:
    let
      f = s1.framework { modules = [ { config.aspects.main.includes = [ out ]; } ]; };
      o = f.fire { thimble = "x"; } (builtins.head (s1.guardsIn f.r.config.aspects.main));
      cnf0 = {
        nodeKinds = null;
        keySemantics.nixos.category = "class";
        inherit (s1.w) moduleArgs;
        aspectModules = [ (R.lambdasMount "lambdas") ];
      };
      schema = s1.w.aspects.mkAspectSchema cnf0;
      p =
        (s1.w.merge.evalModuleTree { } [
          { options.schema = schema.schemaOption; }
          (schema.mkAspectModule { })
          { config.aspects.probe = o; }
        ]).config.aspects.probe;
    in
    builtins.deepSeq (builtins.attrNames p) (
      map (x: x.nixos or null) (p.includes or [ ]) ++ [ p.nixos ] ++ s1.guardsIn p
    );
  # the definitions of one aspect, each a module of its own, and the aspect fired
  s1Main =
    defs:
    (s1.framework { modules = map (d: { config.aspects.main = d; }) defs; }).r.config.aspects.main;
  s1Fired =
    defs:
    let
      f = s1.framework { modules = map (d: { config.aspects.main = d; }) defs; };
    in
    f.fire s1.ctx f.r.config.aspects.main;
  zmId = "{\"declared\":{\"reads\":[\"thimble\"],\"site\":\"[\\\"s1:0\\\",[\\\"aspects\\\",\\\"main\\\",\\\"includes\\\",0]]\"}}";
  # the internal pattern reader, from its unit file (`./tests/pattern.nix`)
  walk = import ../lib/walk.nix {
    T = genAlgebra.term genIdentity.hashIdentity;
    aspects = genAspects;
    merge = genMerge;
    prelude = genPrelude;
  };
  # The closed door's full record, and the root applied with nothing it may fetch.
  d5Full = {
    cnf = {
      nodeKinds = null;
      keySemantics.nixos.category = "class";
      moduleArgs.pkgs = true;
    };
    key = "c2:0";
    lambdasPath = [ "lambdas" ];
  };
  d5Required = [
    "cnf"
    "key"
    "lambdasPath"
  ];
  rootPlanted = import ../default.nix {
    prelude = genPrelude;
    src = _: throw "tests-error rootPlanted: a dependency was resolved before the check";
    bogus = 1;
  };
  # THE TERMINAL'S REFUSALS (`./tests/terminal.nix` reads their codes). The door returns them as
  # values; a consumer throws at its own surface with the door's code and message, and these cells
  # are that surface, so the message is pinned exactly.
  tf = import ./tests/_fixtures/terminal.nix args;
  surfaced =
    r:
    builtins.deepSeq (if r ? left then throw "${r.left.code}: ${r.left.witness.message}" else r) null;
  terminalOne =
    instantiate:
    tf.mk {
      at = [ "x" ];
      rules.p =
        { thimble, ... }:
        [
          (tf.realize {
            name = "t";
            inherit instantiate;
          })
        ];
    };
  terminalWith =
    instantiate: args:
    let
      c = terminalOne instantiate;
    in
    c.terminalAt (c.at "x" "t") "x" args;
  withPkgs = {
    pkgs = "PKGS";
    modules = [ ];
  };
  terminalErrors = {
    # A closed pattern given an argument it does not name: Nix aborts `called with unexpected
    # argument 'pkgs'`; the door names it.
    test-terminal-closed-pattern-given-an-unnamed-argument-is-refused-by-name = {
      expr = surfaced (terminalWith ({ modules }: modules) withPkgs);
      expectedError.msg = exactly "terminal-args-unexpected: the terminal callback's closed pattern does not accept argument(s) [\"pkgs\"] the terminal passes; add `...` to accept them";
    };
    # `{ }:` given any argument.
    test-terminal-empty-pattern-given-arguments-is-refused-by-name = {
      expr = surfaced (terminalWith ({ }: "none") withPkgs);
      expectedError.msg = exactly "terminal-args-unexpected: the terminal callback takes no arguments (`{ }:`), and the terminal passes [\"modules\",\"pkgs\"]";
    };
    # A required formal the terminal does not pass: Nix aborts `called without required argument`.
    test-terminal-required-argument-absent-is-refused-by-name = {
      expr = surfaced (terminalWith ({ modules, host }: host) { modules = [ ]; });
      expectedError.msg = exactly "required-coordinate-absent: the terminal callback requires argument(s) [\"host\"] the terminal does not pass";
    };
    test-terminal-slot-holding-a-non-callable-is-refused-by-name = {
      expr = surfaced (terminalWith "not a function" { modules = [ ]; });
      expectedError.msg = exactly "terminal-not-callable: the declared terminal slot holds a string, not a callback";
    };
    # A slot id applied without the terminal's `args`.
    test-terminal-slot-without-args-is-refused-by-name = {
      expr = surfaced (terminalWith (_: 1) null);
      expectedError.msg = exactly "terminal-args-absent: the id names a declared terminal slot; the terminal applies it with its own `args`";
    };
    # `args` at an id naming no slot: the door with no plan, and (below) the planned door at a planned root.
    test-terminal-args-at-a-non-slot-is-refused-by-name = {
      expr =
        let
          c = tf.mk {
            planned = false;
            at = [ "x" ];
            rules.p = { thimble, ... }: [ (tf.realize { instantiate = _: 1; }) ];
          };
        in
        surfaced (
          c.door {
            id = c.cfg.rules.p.body.id;
            context.thimble = "x";
            sources.thimble = tf.src "x";
            args.modules = [ ];
          }
        );
      expectedError.msg = exactly "not-a-terminal-slot: `args` is the terminal's; this id names no declared terminal slot";
    };
    test-terminal-args-at-a-planned-root-is-refused-by-name = {
      expr =
        let
          c = tf.mk {
            at = [ "x" ];
            rules.p = { thimble, ... }: [ (tf.realize { instantiate = _: 1; }) ];
          };
        in
        surfaced (
          c.door {
            id = c.cfg.rules.p.body.id;
            context.thimble = "x";
            sources.thimble = tf.src "x";
            args.modules = [ ];
          }
        );
      expectedError.msg = exactly "not-a-terminal-slot: `args` is the terminal's; this id names no declared terminal slot";
    };
    test-terminal-overlapping-slots-are-refused-by-name = {
      expr = surfaced (
        R.terminalSlots {
          terminals = [
            {
              ctor = "realize";
              at = [ "target" ];
            }
            tf.sInst
          ];
        }
      );
      expectedError.msg = exactly "terminal-slots-overlap: two declared terminal slots of `realize` overlap by prefix ([[\"target\",\"instantiate\"],[\"target\"]]); one would replace the other's enclosing value";
    };
    test-terminal-malformed-slot-is-refused-by-name = {
      expr = surfaced (
        R.terminalSlots {
          terminals = [
            {
              ctor = "realize";
              at = [ ];
            }
          ];
        }
      );
      expectedError.msg = exactly "terminal-slot-malformed: a declared terminal slot is `{ ctor; at; }`: ctor one of [\"member\",\"deliver\",\"edge\",\"suppress\",\"realize\"], at a non-empty list of non-empty names";
    };
    test-terminal-slots-not-a-list-is-refused-by-name = {
      expr = surfaced (R.terminalSlots { terminals = "x"; });
      expectedError.msg = exactly "terminal-slots-malformed: a contract's `terminals` is a list of `{ ctor; at; }`; this one is a string";
    };
    # den-hoag-ojne0: a fired source outside refId's domain, where a nested id would be minted from
    # it, is refused by name (it aborted at `idOf` with `attribute 'right' missing`).
    test-terminal-source-outside-refids-domain-is-refused-by-name = {
      expr =
        let
          c = terminalOne (_: 1);
        in
        surfaced (
          c.door {
            id = c.cfg.rules.p.body.id;
            context.thimble = "x";
            sources.thimble = "thimble:x";
          }
        );
      expectedError.msg = exactly "source-identity-malformed: the context's sources must be gen-identity identities (`<kind>:<sha256 hex>`) before a nested closure can be named from them; mint them with `hashIdentity`";
    };
  };
  p = import ./tests/_fixtures/returned-reference.nix args;
  refusal =
    pos:
    "gen-aspects.guard: aspect `${placedMain}`: guard-codomain: the closure's output holds a keyRef as the whole aspect result; put the keyRef in `{ includes = [ ref ]; }` at ${pos}";
  # A closure's output holding a derivation where an aspect is expected: refused, at its position
  # shaped as `derivation` makes one: it holds itself twice over
  drv =
    let
      d = {
        type = "derivation";
        outPath = "/x";
        drvPath = "/y";
        out = d;
        all = [ d ];
      };
    in
    d;
  heldDrv =
    body:
    s1Fire [
      {
        key = "d";
        config.aspects.main.includes = [ ({ thimble, ... }: body) ];
      }
    ] s1.ctx;
  drvRefused =
    pos:
    firstLine "gen-aspects.guard: aspect `main.includes.[\"kd\",\"aspects\",\"main\",\"includes\",0]`: guard-codomain: the closure's output holds a derivation at an aspect position, under a key that is no class and no declared data key (a package goes into a class's content, `meta` or a declared data key) at ${pos}";
in
{
  flake.testsError = {
    test-a-derivation-at-an-undeclared-key-of-an-output-is-refused-by-name = {
      expr = heldDrv { buildTool = drv; };
      expectedError.msg = drvRefused ''["buildTool"]'';
    };
    # a misspelt class beside the package: refused, where stopping the search alone would serve it
    test-a-misspelt-class-beside-a-derivation-is-refused = {
      expr = heldDrv {
        buildTool = drv;
        nixoss.marks = [ "typo" ];
      };
      expectedError.msg = drvRefused ''["buildTool"]'';
    };
    test-a-nested-derivation-in-an-output-is-refused-by-name = {
      expr = heldDrv { sub.buildTool = drv; };
      expectedError.msg = drvRefused ''["sub","buildTool"]'';
    };
    test-a-derivation-as-the-whole-output-is-refused-by-name = {
      expr = heldDrv drv;
      expectedError.msg = drvRefused "[]";
    };
    test-a-derivation-in-the-includes-of-an-output-is-refused-by-name = {
      expr = heldDrv { includes = [ drv ]; };
      expectedError.msg = drvRefused ''["includes",0]'';
    };
    # an aspect that declares all three names is taken for a package: the door's refusal says so
    test-a-closure-under-a-set-taken-for-a-package-says-so = {
      expr =
        let
          f = s1.framework {
            modules = [
              {
                config.aspects.main = {
                  type = "derivation";
                  outPath = "/x";
                  drvPath = "/y";
                  includes = [ s1.inner ];
                };
              }
            ];
          };
        in
        map (f.fire s1.ctx) (s1.guardsIn f.r.config.aspects.main);
      expectedError.msg =
        genPrelude.escapeRegex "It does not search a set holding `outPath` and `drvPath` with `type = \"derivation\"`, which it takes for a package: where the closure is written under such a set, rename one of those keys, or write the package in a class's content, `meta` or a data key"
        + "$";
    };
    test-returned-key-ref-is-refused-by-name = {
      expr = p.fire (_: p.ref "y");
      expectedError.msg = exactly (refusal "[]");
    };
    test-returned-key-ref-under-mk-if-is-refused-by-name = {
      expr = p.fire (_: genMerge.mkIf true (p.ref "y"));
      expectedError.msg = exactly ''gen-rules.mkApply: guard-codomain: the closure's output holds a keyRef as the whole aspect result; put the keyRef in `{ includes = [ ref ]; }` at ["content"]'';
    };
    test-returned-missing-key-ref-is-refused-by-name = {
      expr = p.fire (_: p.ref "absent");
      expectedError.msg = exactly (refusal "[]");
    };
    test-include-functor-with-a-bad-header-is-refused-by-name = {
      expr = (p.facts (_: [ (p.functor { thimble = 1; }) ])).includesOf.main;
      expectedError.msg = exactly ''gen-rules.defunctionalize: include element at ["aspects","main","includes",0] has invalid __functionArgs; supply a map from argument names to Booleans'';
    };
    test-aspect-path-non-boolean = {
      expr =
        (import ./tests/_fixtures/retention.nix args {
          entry = {
            path = [ "aspects" ];
            retainsLifts = "yes";
          };
        }).typed;
      expectedError.msg = exactly ''gen-rules.defunctionalize: aspect-path-entry: an `aspectPaths` entry is a path (a list of attribute names) or `{ path; retainsLifts ? false; }` with `path` a list and `retainsLifts` a Boolean; got {"path":"list","retainsLifts":"string"}'';
    };
    test-aspect-path-unknown-field = {
      expr =
        (import ./tests/_fixtures/retention.nix args {
          entry = {
            path = [ "aspects" ];
            retainsLifts = true;
            mode = "x";
          };
        }).typed;
      expectedError.msg = exactly ''gen-rules.defunctionalize: aspect-path-entry: an `aspectPaths` entry is a path (a list of attribute names) or `{ path; retainsLifts ? false; }` with `path` a list and `retainsLifts` a Boolean; got {"mode":"string","path":"list","retainsLifts":"bool"}'';
    };
    test-aspect-path-non-list = {
      expr =
        (import ./tests/_fixtures/retention.nix args {
          entry = {
            path = "aspects";
            retainsLifts = true;
          };
        }).typed;
      expectedError.msg = exactly ''gen-rules.defunctionalize: aspect-path-entry: an `aspectPaths` entry is a path (a list of attribute names) or `{ path; retainsLifts ? false; }` with `path` a list and `retainsLifts` a Boolean; got {"path":"string","retainsLifts":"bool"}'';
    };
    test-aspect-path-missing-path = {
      expr =
        (import ./tests/_fixtures/retention.nix args {
          entry = {
            retainsLifts = true;
          };
        }).typed;
      expectedError.msg = exactly ''gen-rules.defunctionalize: aspect-path-entry: an `aspectPaths` entry is a path (a list of attribute names) or `{ path; retainsLifts ? false; }` with `path` a list and `retainsLifts` a Boolean; got {"retainsLifts":"bool"}'';
    };
    # `lambdaPath` planted beside `lambdasPath` is refused by name through the shared check.
    test-an-unknown-option-on-defunctionalize-is-refused-by-name = {
      expr = R.defunctionalize (d5Full // { lambdaPath = [ "lambdas" ]; }) { x = 1; };
      expectedError.msg = exactly (
        genPrelude.refusals.unknownOption "gen-rules.defunctionalize" (
          d5Required
          ++ [
            "declared"
            "aspectPaths"
            "rulePaths"
          ]
        ) "lambdaPath"
      );
    };
    # A missing required field is refused by name, before the options check.
    test-a-missing-field-on-defunctionalize-is-refused-by-name = {
      expr = R.defunctionalize (removeAttrs d5Full [ "cnf" ]) { x = 1; };
      expectedError.msg = exactly (
        genPrelude.refusals.missingField "gen-rules.defunctionalize" d5Required "cnf"
      );
    };
    # An unknown root argument is refused by name before `forced` resolves anything, so the
    # throwing `src` is never reached.
    test-an-unknown-root-argument-is-refused-by-name-before-any-dependency = {
      expr = builtins.deepSeq rootPlanted true;
      expectedError.msg = exactly (
        genPrelude.refusals.unknownOption "gen-rules" (builtins.attrNames (
          builtins.functionArgs (import ../default.nix)
        )) "bogus"
      );
    };
    test-a-function-at-a-class-key-over-an-undeclared-coordinate-is-refused-by-name = {
      expr = builtins.deepSeq (node [
        { fw.aspects.bad.nixos = { undeclaredCoord, ... }: { }; }
      ] "bad") null;
      expectedError.msg = exactly "gen-rules.defunctionalize: fixture:0 at [\"fw\",\"aspects\",\"bad\",\"nixos\"]: a function at a class key that is neither a module function of `cnf.moduleArgs` nor a closure over declared coordinates; declare a module function of `cnf.moduleArgs`, or a closure at an aspect position";
    };

    # G3/Q7 as amended (den-hoag-6v77n): under the open world a defaulted formal names no coordinate, so
    # the function is a class module and the module system answers it, as it answers any module: an
    # open pattern by looking the formal up, a closed one by its unexpected arguments.
    test-a-defaulted-formal-at-a-class-key-under-the-open-world-is-looked-up-by-the-module-system = {
      expr =
        s1.classMarker
          (s1.framework {
            modules = [
              {
                aspects.main.nixos =
                  {
                    bobbin ? null,
                    ...
                  }:
                  {
                    marker = if bobbin == null then "none" else bobbin;
                  };
              }
            ];
          }).r.config.aspects.main.nixos;
      expectedError.msg = exactly "gen-merge: module argument `bobbin' is not defined";
    };

    test-a-closed-defaulted-formal-at-a-class-key-under-the-open-world-is-refused-by-the-module-system = {
      expr =
        s1.classMarker
          (s1.framework {
            modules = [
              {
                aspects.main.nixos =
                  {
                    bobbin ? null,
                  }:
                  { };
              }
            ];
          }).r.config.aspects.main.nixos;
      expectedError.msg = "called with unexpected argument";
    };

    test-a-function-whose-pattern-cannot-be-read-is-refused-by-name = {
      expr = builtins.deepSeq (node [ { fw.aspects.prim = builtins.head; } ] "prim") null;
      expectedError.msg = exactly "gen-rules.defunctionalize: fixture:0 at [\"fw\",\"aspects\",\"prim\"]: a function whose pattern cannot be read (a primop, or a functor whose __functor is not a lambda); write a closure with a formals pattern, an open pattern or `{ }:`";
    };

    test-a-published-header-that-leaves-out-a-required-name-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (framework {
            modules = [
              {
                fw.rules.r = {
                  __functor = _: { thimble, ... }: [ ];
                  __functionArgs = { };
                };
              }
            ];
          }).config.rules.r
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: fixture:0 at [\"fw\",\"rules\",\"r\"]: a function whose published header leaves out, or calls optional, [\"thimble\"], which its lambda requires; write a closure with a formals pattern, an open pattern or `{ }:`";
    };

    test-a-published-header-that-names-more-than-a-closed-lambda-takes-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (framework {
            modules = [
              {
                fw.rules.r = {
                  __functor = _: { thimble }: [ ];
                  __functionArgs = {
                    thimble = false;
                    bobbin = true;
                  };
                };
              }
            ];
          }).config.rules.r
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: fixture:0 at [\"fw\",\"rules\",\"r\"]: a function whose published header names [\"bobbin\"], which its closed lambda does not accept; write a closure with a formals pattern, an open pattern or `{ }:`";
    };

    test-a-published-header-that-cannot-be-read-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (framework {
            modules = [
              {
                fw.rules.r = {
                  __functor = _: { thimble, ... }: [ ];
                  __functionArgs = {
                    thimble = 5;
                  };
                };
              }
            ];
          }).config.rules.r
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: fixture:0 at [\"fw\",\"rules\",\"r\"]: a function whose published header cannot be read (`__functor` leads to no lambda, or `__functionArgs` is not a map to Booleans); write a closure with a formals pattern, an open pattern or `{ }:`";
    };

    test-a-written-and-a-published-rule-under-one-key-are-refused-by-name = {
      expr =
        builtins.deepSeq
          (genMerge.evalModuleTree { } (
            [
              {
                options.lambdas = R.lambdas;
                options.rules = genMerge.mkOption { type = genMerge.types.listOf genMerge.types.raw; };
              }
            ]
            ++
              map
                (
                  f:
                  R.defunctionalize {
                    cnf = {
                      nodeKinds = null;
                      moduleArgs = { };
                    };
                    key = "one";
                    lambdasPath = [ "lambdas" ];
                    rulePaths = [
                      {
                        path = [ "rules" ];
                        contract = {
                          emits = [ ];
                          binds = null;
                          suppresses = null;
                        };
                      }
                    ];
                  } { rules = [ f ]; }
                )
                [
                  ({ thimble, ... }: [ ])
                  {
                    __functor = _: { thimble, ... }: [ ];
                    __functionArgs.thimble = false;
                  }
                ]
          )).config.lambdas
          null;
      expectedError.msg =
        "^"
        + genPrelude.escapeRegex "gen-rules.lambdas: duplicate-registration: two rules stand at "
        + ".*"
        + genPrelude.escapeRegex ", one with a published header: two modules were lowered under one `key`. Give each module its own."
        + "$";
    };

    test-a-conditional-edge-without-unless-is-refused-by-name = {
      expr = R.conditionalEdge {
        head = "e";
        when = t.always;
        relata = [ "bolt" ];
      };
      expectedError.msg = exactly "gen-rules.conditionalEdge: missing [\"unless\"] (`unless = null` is written for an edge no abnormality defeats)";
    };

    test-a-lambda-condition-is-refused-by-name = {
      expr = R.conditionalEdge {
        head = "e";
        when = _: true;
        unless = null;
        relata = [ "bolt" ];
      };
      expectedError.msg = exactly "gen-rules.conditionalEdge: `when` is a condition term (has, not, all, always); received a lambda";
    };

    test-an-unknown-pattern-field-is-refused-by-name = {
      expr = R.abnormality {
        head = "e";
        when = t.always;
        relata = [ "bolt" ];
        unless = null;
      };
      expectedError.msg = exactly "gen-rules.abnormality: unknown field(s) [\"unless\"]";
    };

    # Two registrations under one id, from different closures, both on the closure's own position: the
    # door unites the tables it reaches and refuses by name. The second is written straight to the
    # aspect's mounted table (the loader carries it).
    test-a-duplicate-registration-id-is-refused-by-name =
      let
        # the id the loader gives `shared`'s closure at `main` (module key `s1:0`), written out so the
        # cell's listing never evaluates the framework
        id = builtins.toJSON {
          declared = {
            reads = [ "thimble" ];
            site = builtins.toJSON [
              "s1:0"
              [
                "aspects"
                "main"
                "includes"
                0
              ]
            ];
          };
        };
      in
      {
        # the function is a definition of `main`, so its record and the written one meet in one table
        expr = builtins.deepSeq (s1Fire [
          { aspects.main = s1.shared; }
          {
            # spelled as the loader's own record, so the table admits it and the door meets both
            aspects.main.lambdas.${id} = {
              inherit id;
              fn = { thimble, ... }: { description = "other-${thimble}"; };
              codomain = "guard";
            };
          }
        ] s1.ctx) null;
        expectedError.msg = genPrelude.escapeRegex "gen-merge: the option `main.lambdas.${builtins.toJSON id}' has conflicting definitions";
      };

    # A record written by hand into an aspect's table, off the closure's position, where the door never
    # looks: the table refuses it by name when it is read (ADR-0025 item 1), never drops it.
    test-a-record-the-loader-did-not-make-is-refused-by-name = {
      expr =
        s1.registered
          (s1.framework {
            modules = [
              { aspects.main = s1.shared; }
              {
                aspects.z.lambdas.${zmId} = {
                  fn = { thimble, ... }: { description = "forged-${thimble}"; };
                  codomain = "guard";
                };
              }
            ];
          }).r.config.lambdas;
      expectedError.msg = genPrelude.escapeRegex "gen-rules.lambdasMount: `lambdas` holds records under [";
    };

    # A record written by hand into the root table, under its identifier: refused by the names, whenever the
    # table is read.
    test-a-hand-written-root-record-is-refused-by-name = {
      expr =
        s1.registered
          (s1.framework {
            modules = [ { imports = [ { config.lambdas.x.fn = 1; } ]; } ];
          }).r.config.lambdas;
      expectedError.msg = exactly "gen-rules.lambdas: the registration table holds [\"x\"], which gen-rules' loader did not file: it holds one table of records per declaration site. Write the closure at an aspect or rule position, and the loader registers it.";
    };

    # The same record naming its own key: the mark is a well-formedness check, not provenance (anyone
    # can write it), so the mount admits it, and the enumerator, uniting the records
    # under one id by the door's `==`, refuses the differing pair by name.
    test-a-differing-record-naming-its-key-is-refused-by-the-enumerator = {
      expr =
        s1.registered
          (s1.framework {
            modules = [
              { aspects.main = s1.shared; }
              {
                aspects.z.lambdas.${zmId} = {
                  id = zmId;
                  fn = { thimble, ... }: { description = "forged-${thimble}"; };
                  codomain = "guard";
                };
              }
            ];
          }).r.config.lambdas;
      expectedError.msg = exactly "gen-rules.registrations: duplicate-registration: [${builtins.toJSON zmId}] are registered by records that differ";
    };

    # A record filed by hand under a site its identifier does not name: refused when that site's table is
    # read, naming the site and the identifier.
    test-a-record-under-another-site-is-refused-by-name =
      let
        site = builtins.toJSON [
          "s1:0"
          [
            "aspects"
            "z"
          ]
        ];
      in
      {
        expr =
          s1.registered
            (s1.framework {
              modules = [
                {
                  imports = [
                    {
                      config.lambdas.${site}.${zmId} = {
                        id = zmId;
                        fn = { thimble, ... }: { description = "other-${thimble}"; };
                        codomain = "guard";
                      };
                    }
                  ];
                }
              ];
            }).r.config.lambdas;
        expectedError.msg = exactly "gen-rules.lambdas: the table of ${site} holds [${builtins.toJSON zmId}], whose identifiers name no closure written there. Write the closure at an aspect or rule position, and the loader registers it.";
      };

    # A load-time closure is registered at the root, and its firing still reads the tables on its own
    # position: a record written there by hand is refused by the mount, and one naming its key unites
    # with the root's and is refused by the door, never passed over because the root holds the id.
    test-a-hand-written-record-on-a-load-time-closures-position-is-refused-by-name = {
      expr = builtins.deepSeq (s1Fire [
        { aspects.main.includes = [ s1.inner ]; }
        {
          aspects.main.lambdas.${zmId} = {
            fn = { thimble, ... }: { description = "forged-${thimble}"; };
            codomain = "guard";
          };
        }
      ] s1.ctx) null;
      expectedError.msg = genPrelude.escapeRegex "gen-rules.lambdasMount: `lambdas` holds records under [";
    };

    test-a-differing-record-naming-its-key-on-a-load-time-closures-position-is-refused-by-name = {
      expr = builtins.deepSeq (s1Fire [
        { aspects.main.includes = [ s1.inner ]; }
        {
          aspects.main.lambdas.${zmId} = {
            id = zmId;
            fn = { thimble, ... }: { description = "forged-${thimble}"; };
            codomain = "guard";
          };
        }
      ] s1.ctx) null;
      expectedError.msg = genPrelude.escapeRegex ": duplicate-registration: 2 tables on the closure's own position register ";
    };

    test-the-aspect-mount-needs-config-among-the-module-arguments = {
      expr = builtins.deepSeq (R.defunctionalize {
        cnf = {
          nodeKinds = null;
          keySemantics.nixos.category = "class";
          moduleArgs.pkgs = true;
          aspectModules = [ (R.lambdasMount "lambdas") ];
        };
        key = "s1:0";
        lambdasPath = [ "lambdas" ];
        aspectPaths = [ [ "aspects" ] ];
      } { aspects.main = { pkgs, ... }: { }; }) null;
      expectedError.msg = exactly "gen-rules.defunctionalize: `cnf.aspectModules` mounts gen-rules' registration table, so a module function at an aspect position is handed to gen-aspects inside a `{ config, ... }:` module, and `config` is not in `cnf.moduleArgs`: gen-aspects would read that module as a context closure. Declare `config` in `cnf.moduleArgs` (the module system passes it to every module).";
    };

    # S1 arm (a) is required wherever the loader lowers aspect positions: an unmounted framework would
    # carry a module function unentered and drop a class closure's guard silently (s1c).
    test-a-loader-over-aspect-positions-without-the-mount-is-refused-by-name = {
      expr = builtins.deepSeq (R.defunctionalize {
        cnf = {
          nodeKinds = null;
          keySemantics.nixos.category = "class";
          inherit (w) moduleArgs;
        };
        key = "s1:0";
        lambdasPath = [ "lambdas" ];
        aspectPaths = [ [ "aspects" ] ];
      } { aspects.main = { config, ... }: { nixos = { bobbin, ... }: { }; }; }) null;
      expectedError.msg = exactly "gen-rules.defunctionalize: `aspectPaths` is set and `cnf.aspectModules` holds no `lambdasMount`: a module function written at an aspect position would be carried unentered, and a closure in its result would reach gen-aspects unlowered (at a class key, delivered with its guard dropped). Mount gen-rules' registration table inside the aspect submodule: put `genRules.lambdasMount \"<name>\"` in `cnf.aspectModules`, and hand that one cnf to `mkAspectSchema`, `defunctionalize` and `mkApply`.";
    };

    test-a-second-mount-is-refused-by-name = {
      expr = builtins.deepSeq (R.defunctionalize {
        cnf = {
          nodeKinds = null;
          keySemantics.nixos.category = "class";
          inherit (w) moduleArgs;
          aspectModules = [
            (R.lambdasMount "lambdas")
            (R.lambdasMount "closures")
          ];
        };
        key = "s1:0";
        lambdasPath = [ "lambdas" ];
        aspectPaths = [ [ "aspects" ] ];
      } { }) null;
      expectedError.msg = exactly "gen-rules.defunctionalize: `cnf.aspectModules` holds 2 `lambdasMount` entries (lambdas, closures): a framework mounts gen-rules' registration table once.";
    };

    # Inside the aspect submodule the mount's name is the registration table, so a nested aspect of that
    # name is table content: the table holds registration records only and refuses anything else.
    test-a-nested-aspect-named-as-the-mount-is-refused-by-name = {
      expr =
        s1.registered
          (s1.framework {
            modules = [ { aspects.main.lambdas.nixos = { bobbin, pkgs, ... }: { marker = "delivered"; }; } ];
          }).r.config.lambdas;
      expectedError.msg = exactly "gen-rules.lambdasMount: `lambdas` is gen-rules' registration table, mounted inside the aspect submodule, and it holds [\"nixos\"], which are not registration records (`{ fn; codomain; }`): a nested aspect cannot be named `lambdas`. Rename the aspect, or mount the table under another name.";
    };

    # The one mismatch the mount leaves formable: the schema built from a cnf WITHOUT the mount while the
    # loader and the door read one WITH it. The table key is then a freeform nested aspect, and the
    # registered record is refused by gen-aspects at its position, never served.
    test-a-schema-without-the-mount-refuses-the-registered-closure-at-its-position =
      let
        cnf0 = {
          nodeKinds = null;
          keySemantics.nixos.category = "class";
          inherit (w) moduleArgs;
          aspectModules = [ (R.lambdasMount "lambdas") ];
        };
        schema = w.aspects.mkAspectSchema (builtins.removeAttrs cnf0 [ "aspectModules" ]);
        r = w.merge.evalModuleTree { } [
          { options.schema = schema.schemaOption; }
          (schema.mkAspectModule { })
          {
            options.lambdas = R.lambdas;
            config._module.args.pkgs = "P";
          }
          (R.defunctionalize {
            cnf = cnf0;
            key = "s1:0";
            lambdasPath = [ "lambdas" ];
            aspectPaths = [ [ "aspects" ] ];
          } { config.aspects.main = s1.shared; })
        ];
        vocab = w.aspects.mkGuardVocab (
          cnf0
          // {
            ref = R.mkApply {
              inherit (r.config) lambdas;
              cnf = cnf0;
            };
          }
        );
      in
      {
        expr = builtins.deepSeq (map (vocab.applyGuardWith {
          context = s1.ctx;
          sources = s1.srcs;
          scope = { };
        }) (s1.guardsIn r.config.aspects.main)) null;
        # the record's two leaves under gen-aspects' freeform slot are both refused, and which one
        # is named first is the evaluator's order: its identifier (a string; Nix, Determinate) or its
        # closure (Lix)
        expectedError.msg =
          "^"
          + genPrelude.escapeRegex "gen-aspects: aspect `main"
          + "(`: orphan leaf at `main\\.lambdas\\..*\\.id`|\\.lambdas\\..*\\.fn`: a context closure reached a gen-aspects-typed position)";
      };

    # s1e: a class closure inside a module function, reading `bobbin`, fired at a context without it
    # under the open world: refused at the door node by name, never in gen-merge.
    test-s1e-at-a-context-without-its-coordinate-is-refused-by-name = {
      expr = builtins.deepSeq (s1Fire [
        { aspects.main = { config, ... }: { nixos = { bobbin, pkgs, ... }: { marker = "u-${bobbin}"; }; }; }
      ] { thimble = "x"; }) null;
      expectedError.msg =
        "^"
        + genPrelude.escapeRegex "gen-aspects.guard: aspect `${placedInModuleFn}`: absent-coordinate: {\"name\":\"bobbin\"}";
    };

    # An order round a whole configuration, below another property: refused at the key that is read.
    test-an-order-round-a-whole-configuration-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            ({ config, ... }: genMerge.mkIf true (genMerge.mkBefore { nixos.marker = "B"; }))
          ]).nixos
          null;
      expectedError.msg = exactly "gen-rules: s1:0 at [\"aspects\",\"main\",\"content\"]: a `mkOrder`, `mkBefore` or `mkAfter` stands round a whole configuration (`nixos`), and orders no list there; write it round the list it orders";
    };

    # The same round the whole result, which gen-merge alone would refuse by its `_type`.
    test-an-order-round-a-whole-result-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            ({ config, ... }: genMerge.mkBefore { nixos.marker = "B"; })
          ]).nixos
          null;
      expectedError.msg = exactly "gen-rules: s1:0 at [\"aspects\",\"main\"]: a `mkOrder`, `mkBefore` or `mkAfter` stands round a whole configuration (`nixos`), and orders no list there; write it round the list it orders";
    };

    # Beside a guard too, where the text was gen-merge's, of an `includes` that nobody wrote.
    test-an-order-round-a-whole-result-beside-a-guard-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Fired [
            ({ thimble, ... }: { nixos.marker = "g"; })
            ({ config, ... }: genMerge.mkBefore { nixos.marker = "B"; })
          ]).nixos
          null;
      expectedError.msg = "a `mkOrder`, `mkBefore` or `mkAfter` stands round a whole configuration \\(`nixos`\\), and orders no list there";
    };

    # A path, by its file, its aspect and itself; the remedy serves (`tests/module-function-result.nix`).
    test-a-path-that-a-module-function-returned-is-refused-by-name = {
      expr = builtins.deepSeq ((s1.framework {
        modules = [ ./tests/_fixtures/module-function-result/returns-a-path.nix ];
      }).r.config.aspects.main.nixos
      ) null;
      expectedError.msg = "^gen-rules\\.defunctionalize: .*/module-function-result/returns-a-path\\.nix at \\[\"aspects\",\"main\"\\]: a module function returned the path .*/module-function-result/file\\.nix, which is no module there; return `\\{ imports = \\[ <the path> \\]; \\}`$";
    };

    # The same beside a guard, where gen-aspects would import the file as it stands.
    test-a-path-beside-a-guard-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Fired [
            (genAspects.guard (genAlgebra.term genIdentity.hashIdentity).term.always { nixos.marker = "g"; })
            ({ config, ... }: ./tests/_fixtures/module-function-result/file.nix)
          ]).nixos
          null;
      expectedError.msg = "a module function returned the path .*/module-function-result/file\\.nix, which is no module there";
    };

    # A context function can't be told before an entity is known, so an order has nothing of it to order.
    test-an-order-round-a-closure-beside-a-guard-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Fired [
            (genAspects.guard (genAlgebra.term genIdentity.hashIdentity).term.always { nixos.marker = "g"; })
            ({ config, ... }: genMerge.mkBefore ({ thimble, ... }: { nixos.marker = thimble; }))
          ]).nixos
          null;
      expectedError.msg = "a `mkOrder`, `mkBefore` or `mkAfter` stands round a function in what a module function returned, and orders no list there";
    };

    # A module function is applied once.
    test-a-function-that-a-module-function-returned-is-refused-by-name = {
      expr = builtins.deepSeq (s1Main [ ({ config, ... }: { config, ... }: { }) ]).nixos null;
      expectedError.msg = exactly "gen-rules.defunctionalize: s1:0 at [\"aspects\",\"main\"]: a module function returned another function. It is applied once, to the module arguments, and must return the module itself; take every argument in one pattern";
    };

    # An override round a whole configuration, which gen-merge refuses by an `includes` that nobody wrote.
    test-an-override-round-a-whole-configuration-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            ({ config, ... }: genMerge.mkForce { nixos.marker = "B"; })
          ]).includes
          null;
      expectedError.msg = "option `main\\.includes' has definitions `listOf' cannot consume \\(s1:0 at \\[\"aspects\",\"main\"\\], where an override \\(`mkForce`, `mkDefault`, `mkOverride`\\) stands round a whole configuration; write the priority at each key\\)";
    };

    test-a-function-of-the-coordinates-beside-the-keys-of-a-module-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            (
              { config, ... }:
              {
                imports = [ { nixos = { thimble, ... }: { marker = thimble; }; } ];
                description = "d";
              }
            )
          ]).includes
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: s1:0\#imports.0 at [\"aspects\",\"main\",\"nixos\"]: a function of the coordinates, in a result where `imports`, `require` or another key of a module stands beside settings; write what it returns as a definition of its own, outside any module function: `{ host, ... }: { … }`";
    };

    # An override round a set that names modules, which would be lost under it.
    test-an-override-round-a-set-with-imports-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            (
              { config, ... }:
              genMerge.mkForce {
                imports = [ ./tests/_fixtures/module-function-result/file.nix ];
                nixos.marker = "B";
              }
            )
          ]).includes
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: s1:0 at [\"aspects\",\"main\",\"content\"]: an override (`mkForce`, `mkDefault`, `mkOverride`) stands round a set with `imports`, which is a key of a module and no setting; write it among them without the override, and the priority at each key: `{ imports = …; <key> = mkForce …; }`";
    };

    test-an-override-round-a-set-with-config-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            (
              { config, ... }:
              genMerge.mkForce {
                config.nixos.marker = "B";
                description = "d";
              }
            )
          ]).includes
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: s1:0 at [\"aspects\",\"main\",\"content\"]: an override (`mkForce`, `mkDefault`, `mkOverride`) stands round a set with `config`, which is a key of a module and no setting; write what it holds among the other settings, and the priority at each key";
    };

    # Beside a guard too, which another function returned: there gen-merge alone ends the evaluation.
    test-an-imports-that-is-no-list-in-a-required-module-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            (
              { config, ... }:
              {
                require = [ { imports = { }; } ];
                nixos.marker = "B";
              }
            )
          ]).nixos
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: s1:0\#imports.0 at [\"aspects\",\"main\"]: `imports` is a set, and names a list of modules; write `imports = [ … ]`";
    };

    test-a-key-of-a-module-that-is-a-setting-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            (
              { config, ... }:
              {
                imports = [
                  (genMerge.mkIf true {
                    imports = [ ./tests/_fixtures/module-function-result/file.nix ];
                    nixos.marker = "B";
                  })
                ];
                description = "d";
              }
            )
          ]).includes
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: s1:0\#imports.0 at [\"aspects\",\"main\",\"content\"]: `imports` is a key of a module and no setting, and stands under a condition, in an `mkMerge` or in `config`, in a result where `imports`, `require` or another key of a module stands beside settings; write it in a module of its own, `{ imports = …; }`, beside the one that holds the settings, and a condition on a module inside that module";
    };

    test-a-require-that-is-no-list-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            (
              { config, ... }:
              {
                require = null;
                nixos.marker = "B";
              }
            )
          ]).nixos
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: s1:0 at [\"aspects\",\"main\"]: `require` is a null, and names a list of modules; write `require = [ … ]`";
    };

    test-an-overridden-closure-brought-beside-settings-is-refused-by-name = {
      expr =
        builtins.deepSeq
          (s1Main [
            (
              { config, ... }:
              {
                imports = [ (genMerge.mkDefault { nixos = { thimble, ... }: { marker = thimble; }; }) ];
                description = "d";
              }
            )
          ]).includes
          null;
      expectedError.msg = exactly "gen-rules.defunctionalize: s1:0\#imports.0 at [\"aspects\",\"main\",\"content\"]: an override (`mkForce`, `mkDefault`, `mkOverride`) stands round a whole configuration (`nixos`), in a result where `imports`, `require` or another key of a module stands beside settings; write the priority at each key: `{ <key> = mkForce …; }`";
    };

    # A closure in the result of a module function a closure returned.
    test-a-closure-in-a-module-function-output-is-refused-by-name = {
      expr = builtins.deepSeq (s1Down (
        { thimble, ... }: { config, ... }: { nixos = { bobbin, pkgs, ... }: { }; }
      )) null;
      expectedError.msg = exactly "gen-rules.mkApply: guard-codomain: the closure registered under ${zmId} returned a module function whose result holds a closure at [\"nixos\"]; the door cannot register it, because it exists only under the module system's arguments. Write the closure in an attrset output, where it becomes a nested door node, or as a guard term.";
    };

    # The includes form, which gen-aspects refused with a hint naming the framework's
    # surface the closure was already written through.
    test-an-include-closure-in-a-module-function-output-is-refused-by-name = {
      expr = builtins.deepSeq (s1Down (
        { thimble, ... }: { config, ... }: { includes = [ ({ bobbin, ... }: { }) ]; }
      )) null;
      expectedError.msg = exactly "gen-rules.mkApply: guard-codomain: the closure registered under ${zmId} returned a module function whose result holds a closure at [\"includes\",0]; the door cannot register it, because it exists only under the module system's arguments. Write the closure in an attrset output, where it becomes a nested door node, or as a guard term.";
    };

    # The same refusal for a module function at an aspect position of an attrset output,
    # named at the closure's own position.
    test-a-closure-in-a-nested-module-function-output-is-refused-by-name = {
      expr = builtins.deepSeq (s1Down (
        { thimble, ... }:
        {
          includes = [ ({ config, ... }: { nixos = { bobbin, pkgs, ... }: { }; }) ];
        }
      )) null;
      expectedError.msg = exactly "gen-rules.mkApply: guard-codomain: the closure registered under ${zmId} returned a module function whose result holds a closure at [\"includes\",0,\"nixos\"]; the door cannot register it, because it exists only under the module system's arguments. Write the closure in an attrset output, where it becomes a nested door node, or as a guard term.";
    };

    # A functor-form module function returned by a closure meets the attrset output's
    # check, never a silent drop.
    test-a-functor-module-function-output-is-refused-by-name = {
      expr = builtins.deepSeq (s1Down (
        { thimble, ... }:
        {
          __functionArgs.config = false;
          __functor = _: { config, ... }: { nixos = { pkgs, ... }: { }; };
        }
      )) null;
      expectedError.msg =
        "^"
        + genPrelude.escapeRegex "gen-aspects.guard: aspect `${placedMain}`: guard-codomain: the closure's output holds a `__functor` record at an aspect position (design open item 9: the framework's vocabulary) at []";
    };

    # A plain sibling's include is typed in the carrier's
    # one evaluation, so firing the module function's closure forces its condition where T4 forces it.
    # It was `T-x` while the plain definition was held raw.
    test-g5-a-plain-sibling-include-condition-is-forced-as-t4-forces-it = {
      expr =
        let
          f = s1.framework {
            modules = [
              g5X
              g5Y
              plainThrow
            ];
          };
          fired = f.fire s1.ctx f.r.config.aspects.main;
        in
        builtins.deepSeq (f.fire s1.ctx (builtins.head (builtins.filter s1.isGuard fired.includes))) null;
      expectedError.msg = exactly "plain condition forced";
    };

    # `../tests/module-fn-description.nix` reads the same program where `description` is not read.
    test-two-descriptions-of-one-aspect-are-refused-by-name = {
      expr =
        let
          f = s1.framework {
            modules = [
              g5X
              {
                key = "y";
                config.aspects.main = { config, ... }: { description = "Y"; };
              }
            ];
          };
        in
        (f.fire s1.ctx f.r.config.aspects.main).description;
      expectedError.msg = genPrelude.escapeRegex "gen-merge: the option `main.description' has conflicting definitions";
    };

    # Its twin with no function at all: two plain sets.
    test-two-descriptions-of-two-plain-sets-are-refused-by-name = {
      expr =
        (s1.framework {
          modules = [
            { aspects.main.description = "G-x"; }
            { aspects.main.description = "Y"; }
          ];
        }).r.config.aspects.main.description;
      expectedError.msg = genPrelude.escapeRegex "gen-merge: the option `main.description' has conflicting definitions";
    };

    # Graph facts read a carrier's plain include as a typed list, so its throwing
    # condition throws catchably, as T4's does. RED: the property marker read as a list aborted
    # uncatchably (`expected a list but found a set`).
    test-graph-facts-over-a-plain-include-condition-throws-catchably = {
      expr = builtins.deepSeq (map (s: s.kind or "?") (
        (genAspects.graphFacts { }
          (s1.framework {
            modules = [
              g5X
              plainThrow
            ];
          }).r.config.aspects
        ).includeSitesOf.main or [ ]
      )) null;
      expectedError.msg = exactly "plain condition forced";
    };

    # A top-level functor whose `__functor` yields no lambda is left unwrapped, and the module
    # system refuses it for that attribute. The message is gen-merge's, so the cell pins the attribute it
    # names, not its wording; `module-fn-shapes` holds the value-plane cell that it refuses catchably.
    test-a-malformed-functor-top-level-module-is-refused-at-its-functor = {
      expr =
        builtins.deepSeq
          (s1.framework {
            modules = [ { __functor = _: 5; } ];
          }).r.config.aspects.main.description
          null;
      expectedError.msg = ".*__functor.*";
    };

    # The lift moves a class-key closure into `includes`; an override or order property
    # would rank it there against other definitions, so it is refused by name, the wrapper's `_type` named.
  }
  # A functor whose pattern cannot be read (its `__functor` yields no lambda, or its
  # `__functionArgs` is not a map to Booleans) is refused by name at a class key, at the loader (its
  # class value and its includes forced, trap 371befb3) and in a door's output, never an uncatchable abort.
  // builtins.listToAttrs (
    builtins.concatMap
      (c: [
        {
          name = "test-a-malformed-functor-${c.name}-at-a-class-key-is-refused-by-name";
          value = {
            expr =
              let
                main = (s1.framework { modules = [ { aspects.main.nixos = c.value; } ]; }).r.config.aspects.main;
              in
              builtins.deepSeq [ main.nixos (s1.guardsIn main) ] null;
            expectedError.msg = exactly "gen-rules.defunctionalize: s1:0 at [\"aspects\",\"main\",\"nixos\"]: a function at a class key that is neither a module function of `cnf.moduleArgs` nor a closure over declared coordinates; declare a module function of `cnf.moduleArgs`, or a closure at an aspect position";
          };
        }
        {
          name = "test-a-malformed-functor-${c.name}-at-a-class-key-in-a-door-output-is-refused-by-name";
          value = {
            expr = builtins.deepSeq (s1Fire [
              { aspects.main.includes = [ ({ thimble, ... }: { nixos = c.value; }) ]; }
            ] s1.ctx) null;
            expectedError.msg =
              "^"
              + genPrelude.escapeRegex "gen-aspects.guard: aspect `${placedMain}`: guard-codomain: the closure's output holds a function at a class key that is neither a module function of `cnf.moduleArgs` nor a closure over declared coordinates at [\"nixos\"]";
          };
        }
      ])
      [
        {
          name = "returning-an-integer";
          value.__functor = _: 5;
        }
        {
          name = "whose-functor-is-not-a-function";
          value.__functor = 5;
        }
        {
          name = "with-integer-functionargs";
          value = {
            __functionArgs = 5;
            __functor = _: { bobbin, ... }: { };
          };
        }
        {
          name = "with-non-boolean-functionargs";
          value = {
            __functionArgs.bobbin = 5;
            __functor = _: { bobbin, ... }: { };
          };
        }
        {
          # Nix applies it, but nixpkgs' one-level `lib.isFunction` does not call it a function
          name = "yielding-a-functor";
          value.__functor = _: { __functor = _: { bobbin, ... }: { }; };
        }
      ]
  )
  // builtins.listToAttrs (
    map
      (c: {
        name = "test-a-class-key-closure-under-${c.ctor}-is-refused-by-name";
        value = {
          expr =
            builtins.deepSeq
              (s1.framework {
                modules = [ { aspects.main.nixos = c.wrap ({ bobbin, pkgs, ... }: { }); } ];
              }).r.config.aspects.main.nixos
              null;
          expectedError.msg = exactly "gen-rules.defunctionalize: s1:0 at [\"aspects\",\"main\",\"nixos\"]: a closure over coordinates at a class key under a property wrapper of `_type = \"${c.type}\"` (`mkOverride`/`mkForce`/`mkDefault`, or `mkOrder`/`mkBefore`/`mkAfter`): the lift moves the definition into `includes`, where that property would rank it against other definitions than the ones it was written beside; ${c.remedy}";
        };
      })
      [
        {
          ctor = "mkForce";
          type = "override";
          wrap = w.merge.mkForce;
          remedy = "write the definition itself as a function of the coordinates, outside any module function: `{ host, ... }: { nixos = mkDefault { … }; }`, with the priority on each key";
        }
        {
          ctor = "mkBefore";
          type = "order";
          wrap = w.merge.mkBefore;
          remedy = "write the closure at an aspect position (`includes`), with the property on the definition it ranks there";
        }
      ]
  )
  # The same closure in a door's output is refused by the guard codomain, at
  # its position in the output.
  // builtins.listToAttrs (
    map
      (c: {
        name = "test-a-class-key-closure-under-${c.ctor}-in-a-door-output-is-refused-by-name";
        value = {
          expr =
            let
              f = s1.framework {
                modules = [
                  {
                    aspects.main.includes = [ ({ thimble, ... }: { nixos = c.wrap ({ bobbin, pkgs, ... }: { }); }) ];
                  }
                ];
              };
            in
            builtins.deepSeq (f.fire s1.ctx (builtins.head (s1.guardsIn f.r.config.aspects.main))) null;
          expectedError.msg =
            "^"
            + genPrelude.escapeRegex "gen-aspects.guard: aspect `${placedMain}`: guard-codomain: the closure's output holds a closure over coordinates at a class key under a property wrapper of `_type = \"${c.type}\"` (`mkOverride`/`mkForce`/`mkDefault`, or `mkOrder`/`mkBefore`/`mkAfter`): the lift moves the definition into `includes`, where that property would rank it against other definitions than the ones it was written beside at [\"nixos\"]";
        };
      })
      [
        {
          ctor = "mkForce";
          type = "override";
          wrap = w.merge.mkForce;
        }
        {
          ctor = "mkBefore";
          type = "order";
          wrap = w.merge.mkBefore;
        }
      ]
  )
  # A whole-body `mkMerge`, `mkOverride` or `mkOrder` as a door's output is refused by gen-aspects
  # by name: a guard does not distribute over it (`./tests/wrapped.nix` asserts that it refuses, and
  # that the same wrapper under a key is an address).
  // builtins.listToAttrs (
    map
      (c: {
        name = "test-a-whole-body-${c.ctor}-as-a-door-output-is-refused-by-name";
        value = {
          expr =
            let
              f = s1.framework {
                modules = [ { aspects.main.includes = [ ({ thimble, ... }: c.wrap) ]; } ];
              };
            in
            builtins.deepSeq (f.fire s1.ctx (builtins.head (s1.guardsIn f.r.config.aspects.main))) null;
          expectedError.msg = exactly "gen-aspects.guard: aspect `${placedMain}`: whole-body-wrapper: the door's output is a module-system `${c.type}` wrapper (`mkMerge`, `mkOverride`/`mkForce`/`mkDefault`, `mkOrder`), which a guard does not distribute over, so its definitions would be lost. Write one guard per definition, or put the wrapper under a key of the body.";
        };
      })
      [
        {
          ctor = "mkForce-keyRef";
          type = "override";
          wrap = genMerge.mkForce (p.ref "y");
        }
        {
          ctor = "mkDefault-keyRef";
          type = "override";
          wrap = genMerge.mkDefault (p.ref "y");
        }
        {
          ctor = "mkOrder-keyRef";
          type = "order";
          wrap = genMerge.mkOrder 5 (p.ref "y");
        }
        {
          ctor = "mkIf-mkForce-keyRef";
          type = "override";
          wrap = genMerge.mkIf true (genMerge.mkForce (p.ref "y"));
        }
        {
          ctor = "mkMerge";
          type = "merge";
          wrap = w.merge.mkMerge [ { includes = [ s1.inner ]; } ];
        }
        {
          ctor = "mkForce";
          type = "override";
          wrap = w.merge.mkForce { includes = [ s1.inner ]; };
        }
        {
          ctor = "mkBefore";
          type = "order";
          wrap = w.merge.mkBefore { includes = [ s1.inner ]; };
        }
      ]
  )
  // terminalErrors;
}
