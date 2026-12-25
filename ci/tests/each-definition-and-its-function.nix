# AN ASPECT DEFINED MORE THAN ONCE, one definition a function, through this library's loader: a function says something else for each user, may stand in
# the list by value, and may be edited there. The thimble `t` holds the bobbins `v` and `w`; `z` holds none.
{
  genAspects,
  genMerge,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (genMerge) mkForce mkDefault;
  inherit (m) src;
  t = genMerge.types;
  mark = n: { nixos.marks = [ n ]; };
  marksOf =
    ms:
    (genMerge.evalModuleTree { } (
      [
        {
          options.marks = genMerge.mkOption {
            type = t.listOf t.str;
            default = [ ];
          };
        }
      ]
      ++ ms
    )).config.marks;
  # what `main` brings to each thimble: the marks of all instances it reaches there, without those a priority drops
  at =
    modules:
    let
      e = m.framework {
        cnf = {
          keySemantics.nixos.category = "class";
          nodeKinds = [
            "thimble"
            "bobbin"
          ];
        };
        inherit modules;
      };
      aspects = e.r.config.aspects;
      entity = parent: key: n: {
        inherit parent key;
        identity = src n;
        marked = false;
        bindings = { };
      };
      node = n: {
        members = [ (genAspects.graphFacts e.cnf aspects).nodeIdOf.main ];
        sources.thimble = src n;
      };
      r =
        genAspects.instancesFor e.cnf aspects
          {
            suppliers = {
              ${src "t"}.thimble = "t";
              ${src "z"}.thimble = "z";
              ${src "v"}.bobbin = "v";
              ${src "w"}.bobbin = "w";
            };
            containment = {
              t = entity null "thimble" "t";
              z = entity null "thimble" "z";
              v = entity "t" "bobbin" "v";
              w = entity "t" "bobbin" "w";
            };
          }
          {
            t = node "t";
            z = node "z";
          };
      listed = e: builtins.concatLists (builtins.attrValues e);
      told =
        n:
        map (x: x.key) (
          builtins.genericClosure {
            startSet = map (key: { inherit key; }) (listed r.reaches.${n});
            operator = x: map (key: { inherit key; }) (listed (r.arrives.${n}.${x.key} or { }));
          }
        );
      said =
        n: i:
        let
          v = r.vertices.${i}.entry.nixos or null;
        in
        if v == null || r.outranked.${n}.nixos or { } ? ${i} then [ ] else [ v ];
    in
    builtins.mapAttrs
      (
        n: _:
        builtins.sort builtins.lessThan (
          marksOf (builtins.concatMap (said n) (told n))
          # a part written in a list that is for nobody here is declined, not missing
          ++ map (_: "declined") (listed r.declined.arrives.${n})
        )
      )
      {
        t = null;
        z = null;
      };
  def =
    x:
    map (d: {
      aspects.${x} = d;
    });
  own = { bobbin, ... }: mark "k-${bobbin}";
  # the aspect `x`, listed by value in a function of the thimble
  given =
    how: x:
    at (
      def "x" x
      ++ [
        ({ config, ... }: { aspects.main = { thimble, ... }: { includes = [ (how config.aspects.x) ]; }; })
      ]
    );
  asWritten = given (x: x);
  main = x: at (def "main" x);
  # the user's definition lists `r` under a priority, the other one `s`
  listing =
    includes:
    at (
      def "main" [
        ({ bobbin, ... }: mark "k-${bobbin}" // { inherit includes; })
        { includes = [ "s" ]; }
      ]
      ++ def "r" [ ({ thimble, ... }: mark "r") ]
      ++ def "s" [ ({ thimble, ... }: mark "s") ]
    );
in
{
  flake.tests.each-definition-and-its-function = {
    # RED before: `t` had `p` alone
    test-each-user-has-his-own = {
      expr = {
        empty = main [
          own
          { }
        ];
        content = main [
          (mark "p")
          own
        ];
        thimble = main [
          own
          ({ thimble, ... }: mark "p-${thimble}")
        ];
        two = main [
          own
          ({ bobbin, ... }: mark "q-${bobbin}")
        ];
        withDefault = main [
          own
          (
            {
              bobbin ? "nobody",
              ...
            }:
            mark "o-${bobbin}"
          )
        ];
      };
      expected = {
        empty = {
          t = [
            "k-v"
            "k-w"
          ];
          z = [ ];
        };
        content = {
          t = [
            "k-v"
            "k-w"
            "p"
          ];
          z = [ "p" ];
        };
        thimble = {
          t = [
            "k-v"
            "k-w"
            "p-t"
          ];
          z = [ "p-z" ];
        };
        two = {
          t = [
            "k-v"
            "k-w"
            "q-v"
            "q-w"
          ];
          z = [ ];
        };
        # a function that does not need the user holds at the thimble itself, as nixpkgs' would
        withDefault = {
          t = [
            "k-v"
            "k-w"
            "o-nobody"
          ];
          z = [ "o-nobody" ];
        };
      };
    };
    # RED before: refused
    test-given-by-value = {
      expr = {
        empty = asWritten [
          own
          { }
        ];
        content = asWritten [
          (mark "p")
          own
        ];
        two = asWritten [
          own
          ({ bobbin, ... }: mark "q-${bobbin}")
        ];
      };
      expected = {
        empty = {
          t = [
            "k-v"
            "k-w"
          ];
          z = [ ];
        };
        content = {
          t = [
            "k-v"
            "k-w"
            "p"
          ];
          z = [ "p" ];
        };
        two = {
          t = [
            "k-v"
            "k-w"
            "q-v"
            "q-w"
          ];
          z = [ "declined" ];
        };
      };
    };
    # What the edit wrote stands once, however many the aspect speaks for.
    test-edited-where-it-is-listed = {
      expr = {
        content = given (x: x // mark "e") [
          own
          (mark "p")
        ];
        list = given (x: x // { includes = [ ]; }) [
          ({ bobbin, ... }: mark "k-${bobbin}" // { includes = [ (mark "i") ]; })
          (mark "p")
        ];
      };
      expected = {
        content = {
          t = [ "e" ];
          z = [ "e" ];
        };
        list = {
          t = [
            "k-v"
            "k-w"
            "p"
          ];
          z = [ "p" ];
        };
      };
    };
    # a priority on the list of the user's definition ranks against the other one
    test-a-priority-on-a-list = {
      expr = {
        weaker = listing (mkDefault [ "r" ]);
        stronger = listing (mkForce [ "r" ]);
      };
      expected = {
        weaker = {
          t = [
            "k-v"
            "k-w"
            "s"
          ];
          z = [ "s" ];
        };
        stronger = {
          t = [
            "k-v"
            "k-w"
            "r"
          ];
          z = [ "s" ];
        };
      };
    };
  };
}
