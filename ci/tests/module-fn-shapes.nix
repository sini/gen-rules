# Module-function shapes at the door. Two constructions:
#
#   (a)    a closure's OUTPUT that is (or holds) a module function is applied by the module system,
#          under arguments the door never holds: a closure in its result can be neither registered
#          nor scoped, so it is refused by name when applied, and a result holding none is served.
#   (b)    a class-key closure over coordinates only (`nixos = { bobbin, ... }: …`) lifts to a module
#          the door admits, and fires as its module-argument control does.
#   (c)    every callable shape `patternOf` calls liftable lifts and fires, at the loader and in a door's
#          output: a closed pattern is handed exactly its formals, an open one the module system's
#          arguments; a functor is read by its `__functionArgs` or its `__functor`'s lambda, as
#          nixpkgs' `lib.functionArgs` reads it.
#
# Each refusal cell reads the output downstream as an aspect definition in a fresh mounted aspect
# evaluation, the way gen-aspects receives a door node's value.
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
  attempt =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  cls = { bobbin, pkgs, ... }: { marker = "delivered"; };
  modfn = { config, ... }: { nixos = cls; };
  # the closure's output, fired at a context without `bobbin`
  fired =
    out:
    let
      f = m.framework { modules = [ { config.aspects.main.includes = [ out ]; } ]; };
    in
    f.fire { thimble = "x"; } (builtins.head (m.guardsIn f.r.config.aspects.main));
  down =
    o:
    let
      cnf0 = {
        nodeKinds = null;
        keySemantics.nixos.category = "class";
        inherit (m.w) moduleArgs;
        aspectModules = [ (R.lambdasMount "lambdas") ];
      };
      schema = aspects.mkAspectSchema cnf0;
      p =
        (merge.evalModuleTree { } [
          { options.schema = schema.schemaOption; }
          (schema.mkAspectModule { })
          { config.aspects.probe = o; }
        ]).config.aspects.probe;
      inc = builtins.head (builtins.filter (x: !(m.isGuard x)) (p.includes or [ ]) ++ [ { } ]);
      cv = if (p.nixos or null) != null then p.nixos else inc.nixos or null;
    in
    attempt {
      doorNodes = builtins.length (m.guardsIn p);
      class = if cv == null then "absent" else m.classMarker cv;
    };
  run = cls': (m.run { modules = [ { aspects.main.nixos = cls'; } ]; }).fired;
  runIn =
    cls': (m.run { modules = [ { aspects.main = { config, ... }: { nixos = cls'; }; } ]; }).fired;
  # the class value written inside a door's output (the nested path), each fired element read
  runDoor =
    cls':
    let
      f = m.framework {
        modules = [ { aspects.main.includes = [ ({ thimble, ... }: { nixos = cls'; }) ]; } ];
      };
      o = f.fire m.ctx (builtins.head (m.guardsIn f.r.config.aspects.main));
      flat =
        v:
        if builtins.isList v then
          v
        else if (v._type or null) == "merge" then
          builtins.concatMap flat v.contents
        else if (v._type or null) == "if" then
          (if v.condition then flat v.content else [ ])
        else
          [ v ];
    in
    map m.out (builtins.filter (x: builtins.isAttrs x && x ? nixos) (flat (o.includes or [ ])));
  # (c): the class-key shapes, each with the marker it delivers when served
  shapes = {
    closed = { bobbin }: { marker = "cl-${bobbin}"; };
    closedMa = { bobbin, pkgs }: { marker = "cm-${bobbin}-${pkgs}"; };
    # an @-binder over a closed pattern sees exactly its formals
    closedAt =
      { bobbin }@x:
      {
        marker = builtins.concatStringsSep "," (builtins.attrNames x);
      };
    functor = {
      __functionArgs = {
        bobbin = false;
        pkgs = false;
      };
      __functor = _: { bobbin, pkgs, ... }: { marker = "fn-${bobbin}-${pkgs}"; };
    };
    functorBare.__functor = _: { bobbin, ... }: { marker = "fb-${bobbin}"; };
    functorClosed.__functor = _: { bobbin }: { marker = "fc-${bobbin}"; };
    # an open functor over a positional lambda is handed every module argument (7 names: gen-merge's
    # base set `config`, `options`, `prefix`, `specialArgs`, `_class` and `_prefix`, as nixpkgs'
    # doCollect injects them, plus the coordinate)
    functorVar = {
      __functionArgs.bobbin = false;
      __functor = _: args: {
        marker = "fv-${args.bobbin}-${toString (builtins.length (builtins.attrNames args))}";
      };
    };
    # an @-binder over an open pattern sees the module system's arguments: the discriminator, with
    # `functorVar`, against narrowing every pattern
    at =
      { bobbin, ... }@x:
      {
        marker = builtins.concatStringsSep "," (builtins.attrNames x);
      };
  };
  delivered = {
    closed = "cl-b";
    closedMa = "cm-b-P";
    closedAt = "bobbin";
    functor = "fn-b-P";
    functorBare = "fb-b";
    functorClosed = "fc-b";
    # gen-merge injects `_class` and `_prefix` into every module's argument set, as
    # nixpkgs does, so an open pattern sees them; this engine is built with no `lib`, so none appears.
    # It injects `specialArgs` too, the set the evaluation was called with.
    functorVar = "fv-b-7";
    at = "_class,_prefix,bobbin,config,options,prefix,specialArgs";
  };
  # a top-level module in functor form, which the loader wraps by its functor-aware formals
  body = { config, ... }: { config.aspects.main.description = "fm"; };
  topLevel = mod: (m.framework { modules = [ mod ]; }).r.config.aspects.main.description;
in
{
  flake.tests.module-fn-shapes = {
    # (a), N1's shape: the class value is never delivered without its `has bobbin` guard.
    test-a-module-function-output-writing-a-class-closure-is-refused = {
      expr = down (fired ({ thimble, ... }: modfn));
      expected = "refused";
    };

    # (a), the same mechanism one level down: a module function at an aspect position of an attrset
    # output.
    test-a-module-function-nested-in-an-attrset-output-is-refused = {
      expr = down (fired ({ thimble, ... }: { includes = [ modfn ]; }));
      expected = "refused";
    };

    # (a) control: a module-function output whose result holds no closure is served unchanged.
    test-a-module-function-output-holding-no-closure-is-served = {
      expr = down (
        fired (
          { thimble, ... }:
          { config, ... }:
          {
            nixos = { pkgs, ... }: { marker = "plain-${thimble}-${pkgs}"; };
          }
        )
      );
      expected = {
        doorNodes = 0;
        class = "plain-x-P";
      };
    };

    # (a) control: the check is lazy and positional, so a served class value that reads `config`
    # while the merge folds the module's declarations still reads its value.
    test-a-module-function-output-reading-config-at-a-class-key-is-served = {
      expr = down (
        fired (
          { thimble, ... }:
          { config, ... }:
          {
            nixos = if config ? nixos then { marker = "cfg"; } else { marker = "nocfg"; };
          }
        )
      );
      expected = {
        doorNodes = 0;
        class = "cfg";
      };
    };

    # (a) control at the nested position: a module function in an attrset output whose result holds
    # no closure is served.
    test-a-module-function-nested-in-an-attrset-output-holding-no-closure-is-served = {
      expr = down (
        fired (
          { thimble, ... }:
          {
            includes = [
              (
                { config, ... }:
                {
                  nixos = { pkgs, ... }: { marker = "np-${pkgs}"; };
                }
              )
            ];
          }
        )
      );
      expected = {
        doorNodes = 0;
        class = "np-P";
      };
    };

    # (b): a coordinate-only class closure fires, at the aspect and inside a module function, as its
    # module-argument control does.
    test-a-coordinate-only-class-closure-lifts-and-fires = {
      expr = {
        coordinateOnly = attempt (run ({ bobbin, ... }: { marker = "u-${bobbin}"; }));
        coordinateOnlyInModuleFn = attempt (runIn ({ bobbin, ... }: { marker = "u-${bobbin}"; }));
        control = attempt (run ({ bobbin, pkgs, ... }: { marker = "u-${bobbin}-${pkgs}"; }));
      };
      expected = {
        coordinateOnly = [ { nixos = "u-b"; } ];
        coordinateOnlyInModuleFn = [ { nixos = "u-b"; } ];
        control = [ { nixos = "u-b-P"; } ];
      };
    };

    # (c): a functor-form top-level module is served, as gen-merge and nixpkgs serve it.
    test-a-functor-form-top-level-module-is-served = {
      expr = {
        functor = topLevel {
          __functionArgs = builtins.functionArgs body;
          __functor = _: body;
        };
        functorBare = topLevel { __functor = _: body; };
        control = topLevel body;
      };
      expected = {
        functor = "fm";
        functorBare = "fm";
        control = "fm";
      };
    };

    # (c): a functor whose `__functor` yields no lambda is not wrapped; the module system refuses it,
    # catchably.
    test-a-malformed-functor-top-level-module-is-refused = {
      expr = attempt (topLevel {
        __functor = _: 5;
      });
      expected = "refused";
    };
  }
  # (c): each shape lifts and fires at the loader and in a door's output.
  // builtins.listToAttrs (
    builtins.concatMap (n: [
      {
        name = "test-the-${n}-class-closure-lifts-and-fires-at-the-loader";
        value = {
          expr = attempt (run shapes.${n});
          expected = [ { nixos = delivered.${n}; } ];
        };
      }
      {
        name = "test-the-${n}-class-closure-lifts-and-fires-in-a-door-output";
        value = {
          expr = attempt (runDoor shapes.${n});
          expected = [ { nixos = delivered.${n}; } ];
        };
      }
    ]) (builtins.attrNames shapes)
  );
}
