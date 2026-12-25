# `config.includes` IS THE LIST ITS AUTHOR WROTE, for an aspect module beside a guard. Lowering hands a class function over
# as a node of the aspect's `includes`, for delivery; a module that counts, compares or prints the list must not see it.
# RED before: the module saw one element more, and a reader that opened it was refused.
{ genAspects, genMerge, ... }@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (genMerge) mkForce;
  cls = marker: { nixos = { thimble, ... }: { inherit marker; }; };
  guarded = { thimble, ... }: { description = "G"; };
  # what a module sees at each position, by a look at the whole list
  seen =
    at: defs:
    let
      f = m.framework {
        cnf.keySemantics = {
          nixos.category = "class";
          chan = {
            category = "channel";
            option = genMerge.mkOption {
              # `raw`: the looks are read one by one, and one may refuse
              type = genMerge.types.raw;
              default = [ ];
            };
          };
        };
        extra = [
          (
            { config, name, ... }:
            {
              chan = genMerge.mkIf (name == "main") [
                (toString (builtins.length (at config)))
                (builtins.toJSON (at config))
                (if at config == [ "x" ] then "is x" else "other")
              ];
            }
          )
        ];
        modules = map (d: { aspects.main = d; }) (defs ++ [ guarded ]);
      };
    in
    (f.fire m.ctx f.r.config.aspects.main).chan;
  top = seen (c: c.includes);
in
{
  flake.tests.includes-as-written.test-a-class-function-is-no-element-beside-a-guard = {
    expr = {
      alone = top [ (cls "h") ];
      listed = top [ (cls "h" // { includes = [ "x" ]; }) ];
      forced = top [
        (cls "h")
        { includes = mkForce [ "x" ]; }
      ];
      inAFunction = top [ ({ config, ... }: cls "h" // { includes = [ "x" ]; }) ];
      nested = seen (c: c.sub.includes) [ { sub = cls "h" // { includes = [ "x" ]; }; } ];
    };
    expected =
      let
        x = [
          "1"
          "[\"x\"]"
          "is x"
        ];
      in
      {
        alone = [
          "0"
          "[]"
          "other"
        ];
        listed = x;
        forced = x;
        inAFunction = x;
        nested = x;
      };
  };

  # An unnamed part is an element its author listed, also where all it holds is a class function; the part's own list
  # does not count that function either.
  flake.tests.includes-as-written.test-an-unnamed-part-with-a-class-function-is-one-element = {
    expr =
      let
        n = at: defs: builtins.head (seen at defs);
        part = c: (builtins.elemAt c.includes 0).includes;
      in
      {
        part = n (c: c.includes) [ { includes = [ (cls "h") ]; } ];
        partAndOwn = n (c: c.includes) [ (cls "k" // { includes = [ (cls "h") "x" ]; }) ];
        inFired = n (c: c.includes) [ ({ thimble, ... }: { includes = [ (cls "h") ]; }) ];
        partsOwnList = n part [ { includes = [ (cls "h") ]; } ];
        # opened, not only counted
        partsOwnListOpened = builtins.elemAt (seen part [ { includes = [ (cls "h") ]; } ]) 1;
      };
    expected = {
      part = "1";
      partAndOwn = "2";
      inFired = "1";
      partsOwnList = "0";
      partsOwnListOpened = "[]";
    };
  };
}
