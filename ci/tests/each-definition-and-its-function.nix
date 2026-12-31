# AN ASPECT DEFINED MORE THAN ONCE, one definition a function, through this library's loader: a
# function says something else for each user. The thimble `t` holds the bobbins `v` and `w`; `z`
# holds none.
{
  genAspects,
  genMerge,
  genRules,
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
  # what `main` brings to each thimble: the marks of all instances it reaches there, without those a
  # priority drops
  at =
    modules:
    let
      e = m.framework {
        closed = true;
        inherit modules;
      };
      cnf = {
        nodeKinds = [
          "thimble"
          "bobbin"
        ];
        keySemantics.nixos.category = "class";
        aspectModules = [ (genRules.lambdasMount "lambdas") ];
        ref = e.door;
      };
      aspects = e.r.config.aspects;
      entity = parent: key: n: {
        inherit parent key;
        identity = src n;
        marked = false;
        bindings = { };
      };
      node = n: {
        members = [ (genAspects.graphFacts cnf aspects).nodeIdOf.main ];
        sources.thimble = src n;
      };
      r =
        genAspects.instancesFor cnf aspects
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
            cuts = { };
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
            operator = x: map (key: { inherit key; }) (listed (r.nestedAt.${n}.${x.key} or { }));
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
      (n: _: builtins.sort builtins.lessThan (marksOf (builtins.concatMap (said n) (told n))))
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
    # A default list, or one under a weaker priority, stays where the user's function lists nothing.
    # RED in the first cut of this rule: `r` was lost, for what a function gives has an empty list
    # nobody wrote.
    test-a-default-list-beside-a-function-that-lists-nothing = {
      expr =
        let
          beside =
            list:
            at (
              def "main" [
                { includes = list; }
                own
              ]
              ++ def "r" [ ({ thimble, ... }: mark "r") ]
            );
        in
        {
          default = beside (mkDefault [ "r" ]);
          numbered = beside (genMerge.mkOverride 900 [ "r" ]);
        };
      expected =
        let
          rows = {
            t = [
              "k-v"
              "k-w"
              "r"
            ];
            z = [ "r" ];
          };
        in
        {
          default = rows;
          numbered = rows;
        };
    };
    # A bobbin can force its own list. The thimble keeps its independently listed s.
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
            "s"
          ];
          z = [ "s" ];
        };
      };
    };
  };
}
