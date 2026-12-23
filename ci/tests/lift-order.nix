# A LIFTED CLASS VALUE DELIVERS AS ITS STATIC TWIN (den-hoag-ciixa, fix A on gen-rules' side;
# den-hoag-swwk0, the lift's position; specs/den-v2-shared-destination-order-v0.md §2.2 step 2, §3a C3;
# its gate's C-1 and P-2).
#
# The lift's class value is the applied closure itself, with no `imports` envelope, so once
# gen-aspects' instance mint presents it through the class option's definition merge it reaches a
# terminal at the depth an authored static class value does. The lifted node stands FIRST in the
# aspect's `includes`, at the aspect's own position, ahead of its includes.
#
# The terminal is gen-merge (`evalModuleTree`), each member's class value one import of the
# destination module in declared order; every order cell is DIFFERENTIAL against the all-static twin.
# L1 is a closure at an aspect position, fired by the door and reached through `instancesFor`; L2 a
# closure at a class key, lifted, minted through `instanceOf` (the relation reaches a lifted node only
# with den-hoag-42j86). RED at gen-rules 51379a9 with gen-aspects 62ad9a0: the applied lists read after
# the static module, the lifted `mkIf` refuses, and the lifted node reads after the includes.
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
  inherit (m) w;
  M = genMerge;
  A = genAspects;
  tryValue =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  src = k: "entity:" + builtins.hashString "sha256" k;
  ctx = {
    thimble = "x";
  };
  srcs = {
    thimble = src "t";
  };
  own = n: { l = [ "own-${n}" ]; };
  defs = {
    shared.nixos.l = [ "shared" ];
    sPingu.nixos = own "pingu";
    sTux.nixos = own "tux";
    # L1: a closure at an aspect position, its class value written in its result
    aPingu = { thimble, ... }: { nixos = own "pingu"; };
    aTux = { thimble, ... }: { nixos = own "tux"; };
    # L2: a closure at a class key, lifted; open, closed and over a module argument (gate P-2)
    lPingu.nixos = { thimble, ... }: own "pingu";
    lTux.nixos = { thimble, ... }: own "tux";
    lTuxClosed.nixos = { thimble }: own "tux";
    lTuxArg.nixos = { thimble, pkgs, ... }: own "tux-${pkgs}";
    sTuxArg.nixos = { pkgs, ... }: own "tux-${pkgs}";
    # gate C-1: the lifted value under the class-key `mkIf` it was written under
    lIf.nixos = M.mkIf true ({ thimble, ... }: own "pingu");
    lIfF.nixos = M.mkIf false ({ thimble, ... }: own "pingu");
    sIf.nixos = M.mkIf true (own "pingu");
    sIfF.nixos = M.mkIf false (own "pingu");
    # den-hoag-swwk0: an aspect carrying a lift and an include of its own
    withInc = {
      includes = [ { description = "inc"; } ];
      nixos = { thimble, ... }: own "with";
    };
    noLift.includes = [ { description = "inc"; } ];
  };
  f = m.framework { modules = [ { aspects = defs; } ]; };
  as = f.r.config.aspects;
  cnf = {
    nodeKinds = null;
    keySemantics.nixos.category = "class";
    inherit (w) moduleArgs;
    aspectModules = [ (genRules.lambdasMount "lambdas") ];
    ref = f.door;
  };
  rel =
    A.instancesFor cnf as
      {
        suppliers.${src "t"}.thimble = "x";
        containment = { };
      }
      {
        igloo = {
          members = [
            "aPingu"
            "aTux"
          ];
          sources.thimble = src "t";
        };
      };
  guardsOf = n: builtins.filter m.isGuard (as.${n}.includes or [ ]);
  # a member's class value as a reader holds it: a static aspect's off the typed tree; a lambda's off
  # its vertex's `entry`; a lifted one's off the mint's `entry` for its lifted node
  classOf =
    n:
    if rel.reaches.igloo ? ${n} then
      rel.vertices.${builtins.head rel.reaches.igloo.${n}}.entry.nixos or null
    else if guardsOf n != [ ] then
      (A.instanceOf cnf { } {
        aspect = A.aspectId [ "lift" ] { name = n; };
        context = ctx;
        sources = srcs;
      } (builtins.head (guardsOf n))).entry.nixos or null
    else
      as.${n}.nixos;
  listOf =
    ns:
    tryValue
      (M.evalModuleTree { } [
        {
          options.l = M.mkOption {
            type = M.types.listOf M.types.str;
            default = [ ];
          };
          config._module.args.pkgs = "P";
        }
        { imports = builtins.filter A.hasClassContent (map classOf ns); }
      ]).config.l;
  keysOf = n: map (x: if m.isGuard x then "<lifted>" else x.key) as.${n}.includes;
in
{
  flake.tests.lift-order = {
    # C3: L1 and L2 deliver in the all-static twin's order. RED: the applied value defined after the
    # static ones.
    test-an-applied-and-a-lifted-class-value-deliver-in-the-static-twins-order = {
      expr = {
        static = listOf [
          "sPingu"
          "shared"
          "sTux"
        ];
        L1 = listOf [
          "aPingu"
          "shared"
          "aTux"
        ];
        L2 = listOf [
          "lPingu"
          "shared"
          "lTux"
        ];
      };
      expected =
        let
          s = listOf [
            "sPingu"
            "shared"
            "sTux"
          ];
        in
        {
          # reverse definition order of equal-depth imports, the terminal's
          static = [
            "own-tux"
            "shared"
            "own-pingu"
          ];
          L1 = s;
          L2 = s;
        };
    };

    # Gate P-2: the unwrapped lift is a module function by the arguments it forwards, so an open, a
    # closed and a module-argument closure each deliver as their static twin. RED with the envelope
    # removed and nothing declared: the door refuses the open and closed coordinate-only values.
    test-every-lifted-shape-delivers-as-its-static-twin = {
      expr = {
        open = listOf [
          "shared"
          "lTux"
        ];
        closed = listOf [
          "shared"
          "lTuxClosed"
        ];
        moduleArg = listOf [
          "shared"
          "lTuxArg"
        ];
      };
      expected = {
        open = listOf [
          "shared"
          "sTux"
        ];
        closed = listOf [
          "shared"
          "sTux"
        ];
        moduleArg = listOf [
          "shared"
          "sTuxArg"
        ];
      };
    };

    # Gate C-1: the class-key `mkIf` a lifted closure was written under is discharged by the class
    # option's definition merge, as its static twin's is. RED: both arms refuse (the envelope under
    # `mkIf` reached the terminal undischarged).
    test-a-lifted-class-key-condition-is-discharged-as-its-static-twins = {
      expr = {
        L2if = listOf [
          "lIf"
          "shared"
          "sTux"
        ];
        L2ifF = listOf [
          "lIfF"
          "shared"
          "sTux"
        ];
      };
      expected = {
        L2if = listOf [
          "sIf"
          "shared"
          "sTux"
        ];
        L2ifF = listOf [
          "sIfF"
          "shared"
          "sTux"
        ];
      };
    };

    # den-hoag-swwk0: the lifted own content stands at the aspect's own position, ahead of its includes.
    # THE INTENDED MOVE: the aspect's own unnamed include is keyed by its declaration address, which is
    # its index in the lowered definition, so it moves from index 0 to index 1 in an aspect that
    # carries a lift, and in no other (`noLift`). RED: `[ <inc> "<lifted>" ]`, and `withInc`'s index 0.
    test-the-lifted-node-stands-ahead-of-the-includes = {
      expr = {
        order = map (x: if m.isGuard x then "<lifted>" else x.description) as.withInc.includes;
        withInc = builtins.match ".*\"includes\",([0-9]+)]" (builtins.elemAt (keysOf "withInc") 1);
        noLift = builtins.match ".*\"includes\",([0-9]+)]" (builtins.head (keysOf "noLift"));
      };
      expected = {
        order = [
          "<lifted>"
          "inc"
        ];
        withInc = [ "1" ];
        noLift = [ "0" ];
      };
    };
  };
}
