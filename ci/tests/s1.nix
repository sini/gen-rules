# S1, ruled arm (a) (2026-10-05): a closure inside the result of a
# module function written at an aspect position (`main = { config, ... }: { … }`) registers when the
# module system applies the function, because the framework mounts gen-rules' `lambdas` inside
# gen-aspects' aspect submodule (`lambdasMount` in `cnf.aspectModules`), the one cnf the loader and the
# door read. The door reads a closure's table along its own position and unites the records it finds
# with the root's, refusing differing ones by name. These cells read the loader over gen-aspects'
# REAL aspect schema and fire through the door:
#
#   s1a  a closure at `includes` inside the module function: served, as its control is.
#   s1c  a closure over a coordinate at a CLASS KEY inside the module function: lifted with its `has`
#        guard, the same condition as its control. Fired with a module-argument formal, it delivers;
#        a coordinate-only one fires too (`module-fn-shapes.nix`).
#   s1e  the same with a body reading the coordinate: at a context without it, the door node does not
#        fire under a declared set and the door refuses by name under the open world; never gen-merge.
#
# Each carries its control: the same text OUTSIDE the module function, lowered at load.
{
  genRules,
  genAlgebra,
  genIdentity,
  genAspects,
  genProgram,
  genMerge,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (m.w) R merge aspects;
  keySemantics.nixos.category = "class";
  inherit (m)
    w
    D
    src
    ctx
    srcs
    inner
    at
    framework
    isGuard
    guardsIn
    registered
    classMarker
    out
    run
    ids
    A
    B
    C
    Am
    shared
    pinnedVsControl
    ;
in
{
  flake.tests.s1-framework-mounted-lambdas = {
    test-s1a-closure-in-includes-inside-a-module-function-is-served = {
      expr =
        pinnedVsControl { modules = [ { aspects.main = { config, ... }: { includes = [ inner ]; }; } ]; }
          {
            modules = [ { aspects.main.includes = [ inner ]; } ];
          };
      expected =
        let
          v = {
            registrations = 1;
            conditions = [ (w.T.term.all [ (w.T.term.has "thimble") ]) ];
            fired = [ { description = "T-x"; } ];
          };
        in
        {
          pinned = v;
          control = v;
        };
    };

    test-s1c-class-key-closure-inside-a-module-function-keeps-its-guard = {
      expr = {
        # coordinate-only: the condition (its firing is read in module-fn-shapes.nix)
        condition =
          (run { modules = [ { aspects.main = { config, ... }: { nixos = { bobbin, ... }: { }; }; } ]; })
          .conditions;
        conditionControl =
          (run { modules = [ { aspects.main.nixos = { bobbin, ... }: { }; } ]; }).conditions;
        # with a module-argument formal: delivered when `bobbin` is present, not fired when absent
        # under the declared set
        served = pinnedVsControl {
          modules = [ { aspects.main = { config, ... }: { nixos = { bobbin, pkgs, ... }: { }; }; } ];
        } { modules = [ { aspects.main.nixos = { bobbin, pkgs, ... }: { }; } ]; };
        absentClosed =
          pinnedVsControl
            {
              modules = [ { aspects.main = { config, ... }: { nixos = { bobbin, pkgs, ... }: { }; }; } ];
              closed = true;
              context.thimble = "x";
            }
            {
              modules = [ { aspects.main.nixos = { bobbin, pkgs, ... }: { }; } ];
              closed = true;
              context.thimble = "x";
            };
      };
      expected =
        let
          has = [ (w.T.term.all [ (w.T.term.has "bobbin") ]) ];
        in
        {
          condition = has;
          conditionControl = has;
          served = {
            pinned = {
              registrations = 1;
              conditions = has;
              fired = [ { nixos = "none"; } ];
            };
            control = {
              registrations = 1;
              conditions = has;
              fired = [ { nixos = "none"; } ];
            };
          };
          absentClosed = {
            pinned = {
              registrations = 1;
              conditions = has;
              fired = [ "not-fired" ];
            };
            control = {
              registrations = 1;
              conditions = has;
              fired = [ "not-fired" ];
            };
          };
        };
    };

    test-s1e-class-key-closure-reading-its-coordinate-reaches-the-door = {
      expr =
        let
          s1e = { config, ... }: { nixos = { bobbin, pkgs, ... }: { marker = "u-${bobbin}-${pkgs}"; }; };
          f = framework { modules = [ { aspects.main = s1e; } ]; };
          n = builtins.head (guardsIn f.r.config.aspects.main);
        in
        {
          fired = (run { modules = [ { aspects.main = s1e; } ]; }).fired;
          absentClosed =
            (run {
              modules = [ { aspects.main = s1e; } ];
              closed = true;
              context.thimble = "x";
            }).fired;
          doorWithoutBobbin =
            (f.door {
              id = n.body.id;
              context.thimble = "x";
              sources.thimble = srcs.thimble;
            }).left.code;
        };
      expected = {
        fired = [ { nixos = "u-b-P"; } ];
        absentClosed = [ "not-fired" ];
        doorWithoutBobbin = "required-coordinate-absent";
      };
    };

    test-a-module-function-result-carries-its-class-lift-condition =
      let
        read =
          condition:
          let
            f = framework {
              modules = [
                {
                  aspects.main =
                    { config, ... }:
                    {
                      includes = [ ];
                      nixos = merge.mkIf condition ({ bobbin, ... }: { marker = "class-${bobbin}"; });
                    };
                }
              ];
            };
            n = builtins.head (guardsIn f.r.config.aspects.main);
          in
          {
            condition = n.__writtenClassCondition or null;
            inherit (n.body) id;
            all = registered f.r.config.lambdas;
          };
        enabled = read true;
        disabled = read false;
      in
      {
        expr = {
          inherit (enabled) condition;
          disabled = disabled.condition;
          sameId = enabled.id == disabled.id;
          registered = enabled.all == [ enabled.id ] && disabled.all == [ disabled.id ];
        };
        expected = {
          condition = true;
          disabled = false;
          sameId = true;
          registered = true;
        };
      };

    test-registration-ids-come-from-the-written-position = {
      expr = {
        reorder = (ids [ (A true) (B true) C ] "main") == (ids [ C (B true) (A true) ] "main");
        siblingMkIf = (ids [ (A true) (B true) ] "main") == (ids [ (A true) (B false) ] "main");
        # the function's door node (it reads `thimble`); the mkIf'd sibling's (`bobbin`) comes and goes
        inModuleMkIf =
          let
            fnRef =
              cond: builtins.filter (r: builtins.match ".*thimble.*" r != null) (ids [ (Am cond) ] "main").refs;
          in
          fnRef true == fnRef false && builtins.length (fnRef true) == 1;
        sameAsControl = (ids [ (A true) ] "main") == (ids [ (A false) ] "main");
        twoAspects =
          builtins.length
            (ids [
              {
                key = "mod-S";
                config.aspects.main = shared;
                config.aspects.other = shared;
              }
            ] "main").ids;
        twoModules =
          builtins.length
            (ids [
              {
                key = "mod-S1";
                config.aspects.main = shared;
              }
              {
                key = "mod-S2";
                config.aspects.main = shared;
              }
            ] "main").refs;
        # the instrument's red control: modules keyed by index move their ids under a reorder
        indexKeysMove =
          (ids [
            { aspects.main = shared; }
            { aspects.side.description = "u"; }
          ] "main") == (ids [
            { aspects.side.description = "u"; }
            { aspects.main = shared; }
          ] "main");
      };
      expected = {
        reorder = true;
        siblingMkIf = true;
        inModuleMkIf = true;
        sameAsControl = true;
        twoAspects = 2;
        twoModules = 2;
        indexKeysMove = false;
      };
    };

    test-an-aspect-included-by-reference-registers-once = {
      expr = run {
        modules = [
          { aspects.other = shared; }
          ({ config, ... }: { aspects.main.includes = [ config.aspects.other ]; })
        ];
      };
      expected = {
        registrations = 1;
        conditions = [ (w.T.term.all [ (w.T.term.has "thimble") ]) ];
        fired = [ { description = "T-x"; } ];
      };
    };

    # The loader's aspect paths name aspect COLLECTIONS: a key there is an aspect's name, never a class
    # key or the mounted table, so an aspect named as either keeps its guard (classified only at a node).
    test-an-aspect-named-as-the-mount-or-a-class-key-keeps-its-guard =
      let
        named =
          name:
          let
            f = framework {
              modules = [
                {
                  key = "m";
                  config.aspects.${name}.nixos = { bobbin, pkgs, ... }: { marker = "delivered"; };
                }
              ];
            };
            a = f.r.config.aspects.${name};
          in
          {
            registrations = builtins.length (m.registered f.r.config.lambdas);
            guards = builtins.length (guardsIn a);
            nixos = classMarker a.nixos;
          };
        guarded = {
          registrations = 1;
          guards = 1;
          nixos = "none";
        };
      in
      {
        expr = {
          main = named "main";
          mount = named "lambdas";
          classKey = named "nixos";
          mountIncludes =
            (run {
              modules = [ { aspects.lambdas.includes = [ inner ]; } ];
              name = "lambdas";
            }).fired;
        };
        expected = {
          main = guarded;
          mount = guarded;
          classKey = guarded;
          mountIncludes = [ { description = "T-x"; } ];
        };
      };

    # The door's site runs the same walk: a closure returning an aspect by reference hands onward that
    # aspect's table unentered (its records are registrations already), never re-lowered, so no
    # registered closure is applied outside its guard.
    test-a-door-output-holding-a-referenced-aspect-carries-its-table =
      let
        f = framework {
          modules = [
            {
              key = "o";
              config.aspects.other =
                { config, ... }:
                {
                  includes = [ ({ bobbin, ... }: { description = "B-${bobbin}"; }) ];
                };
            }
            (
              { config, ... }:
              {
                key = "m";
                config.aspects.main.includes = [ ({ thimble, ... }: config.aspects.other) ];
              }
            )
          ];
        };
        out = f.fire { thimble = "x"; } (builtins.head (guardsIn f.r.config.aspects.main));
      in
      {
        expr = {
          table = map builtins.attrNames (builtins.attrValues out.lambdas);
          forces = !(w.throws out.lambdas);
        };
        expected = {
          table = [
            [
              "codomain"
              "fn"
              "id"
            ]
          ];
          forces = true;
        };
      };

    # One module handed to the loader twice under one loader key: two records under one id, compared by
    # the root table's `==`. An evaluator split, pre-existing at the load-time closure and enumerated:
    # an evaluator that compares a function by its lambda and environment (Lix) serves the pair, one that
    # compares the value slot (Nix, Determinate) refuses it by name (`../tests-error.nix`'s E1 message).
    test-one-module-loaded-twice-is-the-enumerated-evaluator-split =
      let
        lambdaEnvEq =
          let
            f = x: x;
          in
          f == f;
        twice =
          mod:
          let
            cnf0 = {
              nodeKinds = null;
              inherit keySemantics;
              inherit (w) moduleArgs;
              aspectModules = [ (R.lambdasMount "lambdas") ];
            };
            schema = aspects.mkAspectSchema cnf0;
            load = R.defunctionalize {
              cnf = cnf0;
              key = "s1:0";
              lambdasPath = [ "lambdas" ];
              aspectPaths = [ [ "aspects" ] ];
            };
            r = merge.evalModuleTree { } [
              { options.schema = schema.schemaOption; }
              (schema.mkAspectModule { })
              {
                options.lambdas = R.lambdas;
                config._module.args.pkgs = "P";
              }
              (load mod)
              (load mod)
            ];
            vocab = aspects.mkGuardVocab (
              cnf0
              // {
                ref = R.mkApply {
                  inherit (r.config) lambdas;
                  cnf = cnf0;
                };
              }
            );
            fired = map (vocab.applyGuardWith {
              context = ctx;
              sources = srcs;
              scope = { };
            }) (guardsIn r.config.aspects.main);
          in
          {
            fired = if w.throws fired then "refused" else fired;
            # a load-time pair conflicts in the root table; an in-result pair lives in two aspect
            # tables, which the door unites on the closure's position (`duplicate-registration`), and
            # the enumerator unites by the door's `==`, so it splits as the door does
            root = !(w.throws r.config.lambdas);
            ids =
              if w.throws (m.registered r.config.lambdas) then
                "refused"
              else
                builtins.length (m.registered r.config.lambdas);
          };
      in
      {
        expr = {
          loadTime = twice { config.aspects.main.includes = [ inner ]; };
          inResult = twice { config.aspects.main = shared; };
        };
        expected =
          let
            arm = {
              fired =
                if lambdaEnvEq then
                  [
                    { description = "T-x"; }
                    { description = "T-x"; }
                  ]
                else
                  "refused";
              root = lambdaEnvEq;
              ids = if lambdaEnvEq then 1 else "refused";
            };
          in
          {
            loadTime = arm;
            inResult = arm // {
              root = true;
            };
          };
      };

    # Design Section 3 (b), "it adds no strictness": firing one aspect's door node
    # reads that aspect's table along the closure's own position, never another aspect's `includes`.
    # A throwing condition on `main`'s include is not forced by firing `side`, whether `side`'s
    # closure was met at load or in a module function's result; reading `main` itself does force it
    # (the instrument sees the throw). A record written by hand under the same id at another aspect's
    # table is refused by name wherever that table is read; firing `main` never reads it.
    test-firing-one-aspect-forces-no-other-aspects-include-condition =
      let
        side = inResult: {
          key = "side";
          config.aspects.side =
            if inResult then
              { config, ... }: { includes = [ ({ thimble, ... }: { description = "S-${thimble}"; }) ]; }
            else
              { includes = [ ({ thimble, ... }: { description = "S-${thimble}"; }) ]; };
        };
        main = {
          key = "main";
          config.aspects.main.includes = merge.mkIf (throw "main's include condition was forced") [
            { description = "p"; }
          ];
        };
        fireSide =
          mods:
          let
            f = framework { modules = mods; };
            v = f.fire ctx (builtins.head (guardsIn f.r.config.aspects.side));
          in
          if w.throws v then "THROWS" else v.description;
        readMain =
          let
            f = framework {
              modules = [
                (side false)
                main
              ];
            };
          in
          w.throws f.r.config.aspects.main.includes;
        forged =
          let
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
            f = framework {
              modules = [
                { aspects.main = shared; }
                {
                  aspects.z.lambdas.${id} = {
                    fn = { thimble, ... }: { description = "forged-${thimble}"; };
                    codomain = "guard";
                  };
                }
              ];
            };
          in
          let
            v = map (n: (f.fire ctx n).description) (guardsIn f.r.config.aspects.main);
          in
          {
            # reading `z`'s table refuses the hand-written record by name (`lambdasMount`)
            read = w.throws (registered f.r.config.lambdas);
            # firing `main` reads only `main`'s own position, where the genuine record is
            fire = if w.throws v then "THROWS" else v;
          };
      in
      {
        expr = {
          loadTime = fireSide [
            (side false)
            main
          ];
          inResult = fireSide [
            (side true)
            main
          ];
          inherit readMain forged;
        };
        expected = {
          loadTime = "S-x";
          inResult = "S-x";
          readMain = true;
          forged = {
            read = true;
            fire = [ "T-x" ];
          };
        };
      };

    # The root holds one table per aspect, so an aspect that throws hides no other aspect's closure: not in
    # its own module, not in another. Its own closures and the enumerator, which reads every table, throw.
    # RED: one table for all aspects, whose names walk them all.
    test-a-throwing-aspect-hides-no-other-aspects-closure =
      let
        beside =
          z:
          let
            f = framework {
              modules = [
                {
                  aspects = {
                    main.includes = [ inner ];
                  }
                  // z;
                }
              ];
            };
          in
          if w.throws (fired f) then "THROWS" else fired f;
        fired = f: map (n: (f.fire ctx n).description) (guardsIn f.r.config.aspects.main);
        apart = framework {
          modules = [
            { aspects.main.includes = [ inner ]; }
            { aspects.z = throw "z"; }
          ];
        };
      in
      {
        expr = {
          list = beside { z.includes = throw "z"; };
          element = beside { z.includes = [ (throw "z") ]; };
          whole = beside { z = throw "z"; };
          class = beside { z.nixos = throw "z"; };
          otherModule = if w.throws (fired apart) then "THROWS" else fired apart;
          itself = beside { main.includes = throw "main"; };
          enumerator = w.throws (registered apart.r.config.lambdas);
        };
        expected = {
          list = [ "T-x" ];
          element = [ "T-x" ];
          whole = [ "T-x" ];
          class = [ "T-x" ];
          otherModule = [ "T-x" ];
          itself = "THROWS";
          enumerator = true;
        };
      };

    # KNOWN LIMIT, not wanted behaviour: only the members of an aspect collection are kept apart. A nested
    # aspect's closures register in its member's table, whose names walk the whole member, so a nested aspect
    # that throws hides its sibling's closure and the member's own, though the aspects themselves are read.
    # A table for each nested aspect would lift the limit and turn `main` and `subA` here to served.
    test-known-limit-a-throwing-nested-aspect-hides-its-siblings-closures =
      let
        T-y = { thimble, ... }: { description = "Y-${thimble}"; };
        arm =
          subB:
          let
            f = framework {
              modules = [
                {
                  aspects.main = {
                    includes = [ inner ];
                    subA.includes = [ T-y ];
                    inherit subB;
                  };
                  aspects.side.includes = [ inner ];
                }
              ];
            };
            read =
              a:
              let
                nodes = guardsIn a;
                fired = map (n: (f.fire ctx n).description) nodes;
              in
              {
                nodes = builtins.length nodes;
                fired = if w.throws fired then "THROWS" else fired;
              };
            inherit (f.r.config.aspects) main side;
          in
          {
            main = read main;
            subA = read main.subA;
            side = read side;
          };
        served = description: {
          nodes = 1;
          fired = [ description ];
        };
        hidden = {
          nodes = 1;
          fired = "THROWS";
        };
      in
      {
        expr = {
          throwing = arm (throw "subB");
          control = arm { description = "subB"; };
        };
        expected = {
          throwing = {
            main = hidden;
            subA = hidden;
            side = served "T-x";
          };
          control = {
            main = served "T-x";
            subA = served "Y-x";
            side = served "T-x";
          };
        };
      };

    # The root's names are read while an aspect it registers is being built. RED: one table for all aspects
    # aborts with an infinite recursion `tryEval` does not catch.
    test-the-root-table-is-named-while-an-aspect-is-built = {
      expr =
        (run {
          modules = [
            (
              { config, ... }:
              {
                aspects.main.includes = if config.lambdas ? none then [ ] else [ inner ];
              }
            )
          ];
        }).fired;
      expected = [ { description = "T-x"; } ];
    };

    # Two modules under one loader key write one aspect at two positions: their tables unite record by
    # record. RED: a root whose tables are `raw` compares the two whole and refuses them.
    test-two-modules-under-one-key-unite-in-one-aspects-table = {
      expr =
        let
          f = framework {
            modules = [
              { aspects.main.includes = [ inner ]; }
              {
                key = "s1:0";
                config.aspects.main.nixos = { bobbin, ... }: { marker = "c-${bobbin}"; };
              }
            ];
          };
        in
        builtins.length (registered f.r.config.lambdas);
      expected = 2;
    };

    # A closure fires whatever key its module has, and `1` is not `"1"`. RED: a door that reads only a
    # string key out of a site answers `unregistered` for every other kind.
    test-a-closure-fires-under-every-kind-of-module-key =
      let
        T-y = { thimble, ... }: { description = "Y-${thimble}"; };
        f =
          key:
          framework {
            modules = [
              {
                inherit key;
                config.aspects.main.includes = [ inner ];
              }
              { aspects.side.includes = [ T-y ]; }
              # a module without a closure, under another key
              {
                key = 2.5;
                config.aspects.plain.description = "plain";
              }
            ];
          };
        fire =
          name: g:
          let
            v = map (n: (g.fire ctx n).description) (guardsIn g.r.config.aspects.${name});
          in
          if w.throws v then "THROWS" else v;
        arm = key: {
          main = fire "main" (f key);
          side = fire "side" (f key);
          ids =
            if w.throws (registered (f key).r.config.lambdas) then
              "THROWS"
            else
              builtins.length (registered (f key).r.config.lambdas);
        };
        served = {
          main = [ "T-x" ];
          side = [ "Y-x" ];
          ids = 2;
        };
        idOf = key: (builtins.head (guardsIn (f key).r.config.aspects.main)).body.id;
      in
      {
        expr = {
          string = arm "1";
          integer = arm 1;
          negative = arm (-1);
          path = arm ./s1.nix;
          float = arm 1.5;
          list = arm [
            "h"
            "x"
          ];
          null = arm null;
          bool = arm true;
          apart = idOf 1 != idOf "1";
        };
        expected = {
          string = served;
          integer = served;
          negative = served;
          path = served;
          float = served;
          list = served;
          null = served;
          bool = served;
          apart = true;
        };
      };

    # A module function's closure registers in the table of the aspect it was written at, whatever key its
    # module has, and the door finds it there by its site. The string key is the control, served either way.
    # RED: a door that reads only a string key out of a site answers `unregistered` for the other three,
    # though the enumerator lists the closure. Not shown: a door built with `plan`, a closure at a class key
    # or in a nested aspect, and the other kinds of key, which the cell above reads for a plain closure.
    test-a-module-functions-closure-fires-under-a-key-that-is-no-string =
      let
        arm =
          key:
          let
            f = framework {
              modules = [
                {
                  inherit key;
                  config.aspects.main = shared;
                }
              ];
            };
            node = builtins.head (guardsIn f.r.config.aspects.main);
            answer = f.door {
              inherit (node.body) id;
              context = ctx;
              sources = srcs;
            };
            fired = (f.fire ctx node).description;
          in
          {
            door = if answer ? left then answer.left.code else "served";
            fired = if w.throws fired then "THROWS" else fired;
            ids = builtins.length (registered f.r.config.lambdas);
          };
        served = {
          door = "served";
          fired = "T-x";
          ids = 1;
        };
      in
      {
        expr = {
          string = arm "1";
          integer = arm 1;
          list = arm [
            "h"
            "x"
          ];
          float = arm 1.5;
        };
        expected = {
          string = served;
          integer = served;
          list = served;
          float = served;
        };
      };

    # Two inline imports of a module whose key is an integer write one aspect at the same position: each
    # has a site of its own, by its index, so both closures fire. RED: a site without the index refuses
    # the two as one identifier with two records.
    test-inline-imports-under-an-integer-key-keep-separate-sites = {
      expr =
        let
          f = framework {
            modules = [
              {
                key = 1;
                imports = [
                  { aspects.main.includes = [ inner ]; }
                  { aspects.main.includes = [ ({ thimble, ... }: { description = "Y-${thimble}"; }) ]; }
                ];
              }
            ];
          };
        in
        {
          fired = builtins.sort builtins.lessThan (
            map (n: (f.fire ctx n).description) (guardsIn f.r.config.aspects.main)
          );
          ids = builtins.length (registered f.r.config.lambdas);
        };
      expected = {
        fired = [
          "T-x"
          "Y-x"
        ];
        ids = 2;
      };
    };

    # Records written by hand into the root under their identifier are refused whenever the table is read,
    # also by a lookup of another aspect's closure: by the names, so on every evaluator alike. RED: a root
    # that merges them field by field serves two halves as one record, and an evaluator that compares
    # functions by their lambda (Lix) lists two that differ.
    test-hand-written-root-records-are-refused-by-every-read =
      let
        id =
          (builtins.head (
            guardsIn (framework { modules = [ { aspects.main.includes = [ inner ]; } ]; }).r.config.aspects.main
          )).body.id;
        rec1 = {
          inherit id;
          fn = inner;
          codomain = "guard";
        };
        other = { thimble, ... }: { description = "other-${thimble}"; };
        reads =
          rs:
          let
            f = framework {
              modules = [
                { aspects.side.includes = [ inner ]; }
              ]
              ++ map (r: { imports = [ { config.lambdas.${id} = r; } ]; }) rs;
            };
          in
          {
            ids = w.throws (registered f.r.config.lambdas);
            itself = w.throws (
              f.door {
                inherit id;
                context = ctx;
                sources = srcs;
              }
            );
            anotherAspect = w.throws (f.fire ctx (builtins.head (guardsIn f.r.config.aspects.side)));
          };
        refused = {
          ids = true;
          itself = true;
          anotherAspect = true;
        };
      in
      {
        expr = {
          none = reads [ ];
          halves = reads [
            {
              inherit id;
              fn = inner;
            }
            {
              inherit id;
              codomain = "guard";
            }
          ];
          functions = reads [
            rec1
            (rec1 // { fn = other; })
          ];
          functionsAndCodomains = reads [
            rec1
            {
              inherit id;
              fn = other;
              codomain = "rule";
            }
          ];
          extraField = reads [
            (rec1 // { note = 1; })
            (rec1 // { note = 2; })
          ];
        };
        expected = {
          none = {
            ids = false;
            itself = false;
            anotherAspect = false;
          };
          halves = refused;
          functions = refused;
          functionsAndCodomains = refused;
          extraField = refused;
        };
      };

    # A record filed by hand under a site it was not written at is refused when that site's table is read,
    # by a lookup there or by the enumerator. A lookup elsewhere never opens it. One that contradicts the
    # loader's own record at its right site is refused at the same two reads.
    test-a-record-under-another-site-is-refused-where-it-stands =
      let
        site = builtins.toJSON [
          "s1:0"
          [
            "aspects"
            "side"
          ]
        ];
        idAt =
          name:
          builtins.toJSON {
            declared = {
              reads = [ "thimble" ];
              site = builtins.toJSON [
                "s1:0"
                [
                  "aspects"
                  name
                  "includes"
                  0
                ]
              ];
            };
          };
        at =
          name:
          framework {
            modules = [
              {
                aspects.main.includes = [ inner ];
                aspects.side.includes = [ inner ];
              }
              {
                imports = [
                  {
                    config.lambdas.${site}.${idAt name} = {
                      id = idAt name;
                      fn = { thimble, ... }: { description = "other-${thimble}"; };
                      codomain = "guard";
                    };
                  }
                ];
              }
            ];
          };
        reads =
          f:
          let
            fire = name: w.throws (f.fire ctx (builtins.head (guardsIn f.r.config.aspects.${name})));
          in
          {
            there = fire "side";
            elsewhere = fire "main";
            enumerator = w.throws (registered f.r.config.lambdas);
          };
        refused = {
          there = true;
          elsewhere = false;
          enumerator = true;
        };
      in
      {
        expr = {
          misfiled = reads (at "main");
          contradicts = reads (at "side");
        };
        expected = {
          misfiled = refused;
          contradicts = refused;
        };
      };

    # gen-aspects coerces a module function written beside a second definition of its aspect into an
    # element of that aspect's `includes` (T4, `../../lib/walk.nix` `tableAt`), so its closures register
    # in the element's table while their sites read the aspect. The door finds them there, for a class
    # key and a nested aspect alike, and doing so reads only the coerced aspect's own `includes`: a
    # throwing condition on another aspect's include is not forced. Each fired output is read for what
    # the closure delivers (the lifted class module's `marker`, the nested closure's `description`),
    # and for its key set: the closure wrote no `includes`, so its output holds none, never a forged
    # `[ ]` that would outrank a lower-priority list written beside it (den-hoag-7z9yc (d)).
    test-a-coerced-module-functions-closure-is-found-in-its-include-element =
      let
        coord = { bobbin, pkgs, ... }: { marker = "delivered-${bobbin}"; };
        second = a: { aspects.${a}.description = "second"; };
        fireIn =
          mods: a: pick:
          let
            f = framework { modules = mods; };
            o = f.fire ctx (builtins.head (pick f.r.config.aspects.${a}));
          in
          if w.throws o then
            "THROWS"
          else
            {
              keys = builtins.attrNames o;
              delivered = if o ? nixos then classMarker o.nixos else o.description or "-";
            };
      in
      {
        expr = {
          classKey = fireIn [
            { aspects.main = { config, ... }: { nixos = coord; }; }
            (second "main")
          ] "main" guardsIn;
          nested = fireIn [
            { aspects.main = { config, ... }: { sub.includes = [ inner ]; }; }
            (second "main")
          ] "main" (a: guardsIn (builtins.head a.includes).sub);
          otherCondition = fireIn [
            { aspects.side = { config, ... }: { nixos = coord; }; }
            (second "side")
            {
              aspects.main.includes = merge.mkIf (throw "main's include condition was forced") [
                { description = "p"; }
              ];
            }
          ] "side" guardsIn;
        };
        expected = {
          classKey = {
            keys = [ "nixos" ];
            delivered = "delivered-b";
          };
          nested = {
            keys = [ "description" ];
            delivered = "T-x";
          };
          otherCondition = {
            keys = [ "nixos" ];
            delivered = "delivered-b";
          };
        };
      };

    # A load-time closure's record is in the root table, so its lookup reads only the tables its site
    # names (`../../lib/walk.nix` `tableAtOf`): firing the closure at `main.includes[0]` does not force
    # the condition on a sibling element's `includes`, even where that list holds a closure. Its
    # control, the condition `true`, is served the same.
    test-a-load-time-closures-lookup-forces-no-sibling-include-condition =
      let
        mods = c: [
          {
            key = "first";
            config.aspects.main.includes = [ inner ];
          }
          {
            key = "sibling";
            config.aspects.main.includes = [
              { includes = merge.mkIf c [ ({ thimble, ... }: { description = "Z-${thimble}"; }) ]; }
            ];
          }
        ];
        fireFirst =
          c:
          let
            f = framework { modules = mods c; };
            o = f.fire ctx (builtins.head f.r.config.aspects.main.includes);
          in
          if w.throws o then "THROWS" else o.description;
      in
      {
        expr = {
          throwing = fireFirst (throw "a sibling's include condition was forced");
          control = fireFirst true;
        };
        expected = {
          throwing = "T-x";
          control = "T-x";
        };
      };

    test-the-door-is-fed-inside-the-one-evaluation = {
      expr =
        let
          f = framework {
            modules = [
              { aspects.main = shared; }
              (
                { config, ... }:
                {
                  options.fired = merge.mkOption { type = merge.types.raw; };
                  config.fired = map (
                    (aspects.mkGuardVocab {
                      nodeKinds = null;
                      inherit keySemantics;
                      inherit (w) moduleArgs;
                      ref = R.mkApply {
                        inherit (config) lambdas;
                        cnf = {
                          nodeKinds = null;
                          inherit keySemantics;
                          inherit (w) moduleArgs;
                          aspectModules = [ (R.lambdasMount "lambdas") ];
                        };
                      };
                    }).applyGuardWith
                      {
                        context = ctx;
                        sources = srcs;
                        scope = { };
                      }
                  ) (guardsIn config.aspects.main);
                }
              )
            ];
          };
        in
        f.r.config.fired;
      expected = [ { description = "T-x"; } ];
    };
  };
}
