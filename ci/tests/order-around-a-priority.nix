# AN ORDER BELOW A PRIORITY (`mkForce (mkAfter X)`) reaches the aspect type as ONE definition, with the entry of the closures
# lifted out of `X` under the same two: the type takes both off. RED where the entry is merged beside the order, under the
# priority: the order is then read as keys of the aspect, `X` is refused beside a guard and lost without one.
{ genMerge, ... }@args:
let
  s1 = import ./_fixtures/mounted.nix args;
  inherit (genMerge)
    mkAfter
    mkBefore
    mkForce
    mkIf
    mkMerge
    mkOrder
    mkOverride
    ;
  X = {
    description = "x";
    nixos.marker = "x";
  };
  readSub =
    beside: v:
    let
      f = s1.framework {
        modules = [
          { aspects.main.sub = v; }
          { aspects.main.sub.description = "other"; }
        ]
        ++ beside;
      };
      main = f.r.config.aspects.main;
      sub = (if s1.isGuard main then f.fire s1.ctx main else main).sub;
      r = builtins.tryEval (
        if builtins.isString sub.description then
          "${sub.description} ${s1.classMarker sub.nixos}"
        else
          "read as keys"
      );
    in
    if r.success then r.value else "REFUSED";
  guard = {
    aspects.main = { thimble, ... }: { nixos.marker = "g"; };
  };
in
{
  flake.tests.order-around-a-priority = {
    test-an-order-below-a-priority-is-one-definition = {
      expr =
        builtins.mapAttrs
          (_: v: {
            alone = readSub [ ] v;
            besideGuard = readSub [ guard ] v;
          })
          {
            after = mkForce (mkAfter X);
            before = mkForce (mkBefore X);
            condition = mkForce (mkAfter (mkIf true X));
            merge = mkForce (mkOrder 700 (mkMerge [ X ]));
            otherNumber = mkOverride 60 (mkAfter X);
            inMerge = mkMerge [ (mkForce (mkAfter X)) ];
            underCondition = mkIf true (mkForce (mkBefore X));
          };
      expected = builtins.listToAttrs (
        map
          (name: {
            inherit name;
            value = {
              alone = "x x";
              besideGuard = "x x";
            };
          })
          [
            "after"
            "before"
            "condition"
            "merge"
            "otherNumber"
            "inMerge"
            "underCondition"
          ]
      );
    };
  };
}
