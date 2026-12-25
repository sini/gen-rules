# A FUNCTION INSIDE WHAT A FUNCTION GIVES, UNDER THE DEPTH RULE, through this library's loader.
{
  genAspects,
  genMerge,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  t = genMerge.types;
  inherit (m) src;
  mark = n: { nixos.marks = [ n ]; };
  def = name: value: { aspects.${name} = value; };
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
  # one reader of `main` that binds a `thimble` and a `bobbin`
  relation =
    extra: modules:
    let
      f = m.framework {
        inherit extra modules;
        cnf.keySemantics.nixos.category = "class";
      };
      aspects = f.r.config.aspects;
      r =
        genAspects.instancesFor f.cnf aspects
          {
            suppliers = {
              ${src "t"}.thimble = "x";
              ${src "v"}.bobbin = "v";
            };
            containment = { };
          }
          {
            one = {
              members = [ (genAspects.graphFacts f.cnf aspects).nodeIdOf.main ];
              sources = {
                thimble = src "t";
                bobbin = src "v";
              };
            };
          };
    in
    {
      inherit r;
      entry = r.vertices.${builtins.head r.reaches.one.main}.entry;
      sitesOf = genAspects.includeSitesOfInstance f.cnf aspects r;
    };
in
{
  flake.tests.parts-under-the-depth-rule = {
    # A part with a name that a module may write into is fired where it stands, so it goes down with a taken list like an unnamed one,
    # and stands between its neighbours, as in nixpkgs. RED without the mark being read there: `b a o i p`.
    test-a-named-part-fired-in-place-goes-down-with-its-list = {
      expr =
        let
          entry =
            (relation
              [ ({ name, ... }: { nixos = genMerge.mkIf (name == "nobody") { marks = [ "m" ]; }; }) ]
              [
                (def "other" (
                  { thimble, ... }:
                  mark "o"
                  // {
                    includes = [
                      (mark "a")
                      ({ bobbin, ... }: mark "i" // { name = "q"; })
                      (mark "b")
                    ];
                  }
                ))
                (def "main" (mark "p"))
                ({ config, ... }: def "main" config.aspects.other)
              ]
            ).entry;
        in
        marksOf ([ entry.nixos ] ++ map (e: e.nixos) entry.includes);
      expected = [
        "b"
        "i"
        "a"
        "o"
        "p"
      ];
    };
    # What a part lists by value lies one deeper than what it names, an aspect that holds a guard beside plain content too.
    test-a-part-counts-what-it-gives-by-value = {
      expr =
        let
          x = relation [ ] [
            (def "r" (mark "r"))
            (def "lone" ({ thimble, ... }: mark "l"))
            (def "both" (mark "x"))
            (def "both" ({ thimble, ... }: mark "g"))
            (
              { config, ... }:
              def "main" (
                { thimble, ... }:
                {
                  includes = [
                    (
                      { bobbin, ... }:
                      mark "i"
                      // {
                        includes = [
                          "r"
                          config.aspects.r
                          config.aspects.lone
                          config.aspects.both
                          ({ thimble, bobbin, ... }: mark "j")
                        ];
                      }
                    )
                  ];
                }
              )
            )
          ];
          parts = builtins.filter (iid: builtins.length (x.r.vertices.${iid}.entry.includes or [ ]) == 5) (
            builtins.attrNames x.r.vertices
          );
        in
        map (iid: map (s: s.lower or 0) (x.sitesOf iid)) parts;
      expected = [
        [
          0
          1
          1
          1
          0
        ]
      ];
    };
  };
}
