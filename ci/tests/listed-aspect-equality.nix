# AN ASPECT EQUALS ITSELF WHERE IT IS LISTED, through the loader too. The table an aspect holds has one entry for each definition
# that passed the loader; a finished aspect given by value passes it once more, as one value. Where neither handed a node over,
# the listed value's table is the aspect's own again (gen-aspects lib/place-lifted.nix `listedBack`), so `==` holds between the
# two, as in nixpkgs. RED before: every row but `one`, `content` and `function`.
{ genMerge, ... }@args:
let
  m = import ./_fixtures/mounted.nix args;
  valuesOf =
    body:
    (m.framework {
      cnf.keySemantics.nixos.category = "class";
      modules = map (d: { aspects.x = d; }) body ++ [
        ({ config, ... }: { aspects.host.includes = [ config.aspects.x ]; })
        ({ config, ... }: { aspects.al = config.aspects.x; })
        { aspects.taker.includes = [ "q" ]; }
        ({ config, ... }: { aspects.taker = config.aspects.host; })
      ];
    }).r.config.aspects;
  equal =
    body:
    let
      v = valuesOf body;
    in
    {
      listed = builtins.elem v.x v.host.includes;
      named = v.al == v.x;
      taken = builtins.elem v.x v.taker.includes;
    };
  all = is: {
    listed = is;
    named = is;
    taken = is;
  };
  lists = xs: { includes = xs; };
in
{
  flake.tests.listed-aspect-equality = {
    test-a-listed-aspect-equals-itself = {
      expr = builtins.mapAttrs (_: equal) {
        one = [ (lists [ "a" ]) ];
        twoDefinitions = [
          (lists [ "a" ])
          (lists [ "q" ])
        ];
        empty = [ { } ];
        text = [ { description = "d"; } ];
        switchedOff = [ { nixos = genMerge.mkIf false { o = 1; }; } ];
        ordered = [
          (lists [ "a" ])
          { includes = genMerge.mkBefore [ "q" ]; }
        ];
        nested = [ { sub = lists [ "a" ]; } ];
        nestedTwice = [
          { sub = lists [ "a" ]; }
          { sub = lists [ "q" ]; }
        ];
      };
      expected = {
        one = all true;
        twoDefinitions = all true;
        empty = all true;
        text = all true;
        switchedOff = all true;
        ordered = all true;
        nested = all true;
        nestedTwice = all true;
      };
    };
    # CONTROL: with class content the listed value lies one import deeper, so it is another one, in nixpkgs too
    test-control-one-with-class-content-does-not = {
      expr = builtins.mapAttrs (_: equal) {
        content = [ { nixos.o = 1; } ];
        function = [ { nixos = { thimble, ... }: { o = thimble; }; } ];
      };
      expected = {
        content = all false;
        function = all false;
      };
    };
  };
}
