# Explicitly published callable wrappers (`__functor` + valid bool `__functionArgs`, no aspect
# fields) lower at load-time aspect positions just like lambdas, while malformed, non-callable, and
# extra-field `__functor` records keep their existing treatment.
{
  genRules,
  genAlgebra,
  genIdentity,
  genAspects,
  genProgram,
  genMerge,
  ...
}:
let
  R = genRules;
  M = genMerge;
  A = genAspects;
  P = genProgram;
  I = genIdentity;
  cnf = {
    keySemantics.T.category = "class";
    aspectModules = [ (R.lambdasMount "fw") ];
  };
  sx = "entity:" + builtins.hashString "sha256" "x";
  mkWrapper = args: fn: {
    __functor = _: fn;
    __functionArgs = args;
  };
  load = R.defunctionalize {
    inherit cnf;
    declared = [ "thimble" ];
    key = "a";
    lambdasPath = [
      "fw"
      "lambdas"
    ];
    aspectPaths = [
      [
        "fw"
        "aspects"
      ]
    ];
  };
  decls = {
    options.fw.aspects = M.mkOption {
      type = M.lazyAttrsOf M.raw;
      default = { };
    };
    options.fw.lambdas = R.lambdas;
  };
  evalAspect =
    inc:
    (M.evalModuleTree { } [
      decls
      (load { fw.aspects.a.includes = [ inc ]; })
    ]).config.fw;
  readOut = res: if res ? left then { refused = res.left.code; } else res.right.output;
in
{
  flake.tests.include-functor = {
    test-published-wrapper-context-include-lowers-and-fires-lazily = {
      expr =
        let
          wrapper =
            mkWrapper
              {
                thimble = false;
                unused = true;
              }
              (
                {
                  thimble,
                  unused ? throw "UNASKED",
                  ...
                }:
                {
                  T.marks = [ "ok:${thimble}" ];
                }
              );
          cfg = evalAspect wrapper;
          door = R.mkApply {
            inherit (cfg) lambdas;
            inherit cnf;
            declared = [ "thimble" ];
          };
          ref = builtins.head cfg.aspects.a.includes;
          res = door {
            id = ref.body.id;
            context = {
              thimble = "x";
              unused = throw "UNASKED_CALL";
            };
            sources = {
              thimble = sx;
            };
          };
        in
        {
          lowered = ref.__guard or false;
          marks = (readOut res).T.marks;
        };
      expected = {
        lowered = true;
        marks = [ "ok:x" ];
      };
    };

    test-published-wrapper-module-fn-is-not-lowered-as-closure = {
      expr =
        let
          wrapper = mkWrapper {
            config = false;
          } ({ config, ... }: { T.marks = [ "modfn" ]; });
          cfg = evalAspect wrapper;
          entry = builtins.head cfg.aspects.a.includes;
        in
        {
          isGuard = entry ? __guard;
          isModule = builtins.isFunction entry;
        };
      expected = {
        isGuard = false;
        isModule = true;
      };
    };

    test-non-callable-and-extra-field-functor-stay-unlowered = {
      expr =
        let
          nonCallable = mkWrapper { thimble = false; } 42;
          extraField = {
            __functor = _: { thimble }: { };
            __functionArgs = {
              thimble = false;
            };
            nixos = { };
          };
          c1 = builtins.head (evalAspect nonCallable).aspects.a.includes;
          c2 = builtins.head (evalAspect extraField).aspects.a.includes;
        in
        {
          nonCallableKept = !(c1 ? __guard) && c1 ? __functor;
          extraFieldKept = !(c2 ? __guard) && c2 ? nixos;
        };
      expected = {
        nonCallableKept = true;
        extraFieldKept = true;
      };
    };

    test-malformed-function-args-refused-catchably = {
      expr =
        let
          malformed = mkWrapper { thimble = "not-bool"; } ({ thimble }: { });
        in
        (builtins.tryEval (builtins.deepSeq (evalAspect malformed).aspects.a.includes true)).success;
      expected = false;
    };

    test-published-wrapper-matches-plain-lambda-with-mkif-and-mkforce = {
      expr =
        let
          runWith =
            inc:
            let
              cfg = evalAspect inc;
              door = R.mkApply {
                inherit (cfg) lambdas;
                inherit cnf;
                declared = [ "thimble" ];
              };
              ref = builtins.head cfg.aspects.a.includes;
              fireAt =
                t: s:
                (readOut (door {
                  id = ref.body.id;
                  context = {
                    thimble = t;
                  };
                  sources = {
                    thimble = s;
                  };
                })).T.marks;
            in
            {
              guard = ref.__guard or false;
              reads = ref.body.id;
              atX = M.evalModuleTree { } [
                {
                  options.marks = M.mkOption {
                    type = M.types.listOf M.types.str;
                    default = [ ];
                  };
                }
                { marks = fireAt "x" sx; }
              ];
              atY = M.evalModuleTree { } [
                {
                  options.marks = M.mkOption {
                    type = M.types.listOf M.types.str;
                    default = [ ];
                  };
                }
                { marks = fireAt "y" ("entity:" + builtins.hashString "sha256" "y"); }
              ];
            };
          plain =
            { thimble, ... }:
            {
              T.marks = M.mkIf (thimble == "x") (M.mkForce [ "forced:${thimble}" ]);
            };
          wrapped = mkWrapper { thimble = false; } plain;
          rp = runWith plain;
          rw = runWith wrapped;
        in
        {
          sameGuard = rp.guard == rw.guard;
          sameId = rp.reads == rw.reads;
          xMarks = rp.atX.config.marks == rw.atX.config.marks && rw.atX.config.marks == [ "forced:x" ];
          yMarks = rp.atY.config.marks == rw.atY.config.marks && rw.atY.config.marks == [ ];
        };
      expected = {
        sameGuard = true;
        sameId = true;
        xMarks = true;
        yMarks = true;
      };
    };
  };
}
