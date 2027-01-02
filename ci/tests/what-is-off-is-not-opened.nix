# What a module function returns under a condition that is off is not opened, and the condition is the module system's to
# ask: it may read `config`. Nor is the class of a nested aspect opened before somebody reads it. An aborting value
# stands in each row: if the loader searched it for closures to see what the graph holds, nothing would catch it.
{ genAspects, genMerge, ... }@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (genMerge)
    mkForce
    mkIf
    mkMerge
    ;
  X = abort "a definition that is off";
  B = {
    nixos.marker = "B";
  };
  inner = { thimble, ... }: { nixos.marker = "T-${thimble}"; };
  fn = body: { lib, ... }: body;
  of =
    loaded: defs:
    m.framework {
      inherit loaded;
      modules = [
        {
          key = "m";
          config.aspects.other.nixos.marker = "other";
        }
      ]
      ++ builtins.genList (i: {
        key = "m${toString i}";
        config.aspects.main = builtins.elemAt defs i;
      }) (builtins.length defs);
    };
  # what a host that uses the aspect is given, what one that does not is given, and the graph for both
  read =
    loaded: defs:
    let
      f = of loaded defs;
      a = f.r.config.aspects;
      facts = genAspects.projectionFacts f.cnf a;
    in
    {
      main = m.classMarker a.main.nixos;
      other = m.classMarker a.other.nixos;
      nodes = builtins.filter (n: builtins.substring 0 4 n == "main") facts.nodes;
      sites = builtins.length facts.includeSitesOf.main;
    };
  both = defs: {
    loaded = read true defs;
    unloaded = read false defs;
  };
  plain = {
    main = "B";
    other = "other";
    nodes = [ "main" ];
    sites = 0;
  };
  # the name of a nested aspect is known, also where nothing of it holds
  nodesAt =
    off: v:
    v
    // {
      nodes =
        v.nodes
        ++ (if off ? sub then [ "${builtins.elemAt v.nodes (builtins.length v.nodes - 1)}/sub" ] else [ ]);
    };
  alike = v: {
    loaded = v;
    unloaded = v;
  };
  # where the value that does not open stands
  places = {
    nested.sub = X;
    nestedClass.sub.nixos = X;
    class.nixos = X;
    includes.includes = X;
    element.includes = [ X ];
    misses.sub = { }.nope;
  };
  roads = {
    alone = off: [
      B
      (fn (mkIf false off))
    ];
    besideWhatHolds = off: [
      (fn (mkMerge [
        B
        (mkIf false off)
      ]))
    ];
    byWhatTheAspectSays = off: [
      B
      ({ config, ... }: mkIf (config.name == "another") off)
    ];
    underAMerge = off: [
      B
      (fn (mkIf false (mkMerge [ off ])))
    ];
    underAnOverride = off: [
      B
      (fn (mkIf false (mkForce off)))
    ];
    besideImports = off: [
      (fn {
        imports = [ B ];
        config = mkIf false off;
      })
    ];
    inWhatIsImported = off: [
      B
      (fn { imports = [ (mkIf false off) ]; })
    ];
  };
in
{
  flake.tests.what-is-off-is-not-opened = {
    test-by-each-road = {
      expr = builtins.mapAttrs (_: road: builtins.mapAttrs (_: off: both (road off)) places) roads;
      expected = builtins.mapAttrs (
        _: _: builtins.mapAttrs (_: off: alike (nodesAt off plain)) places
      ) roads;
    };

    test-in-a-nested-aspect = {
      expr = builtins.mapAttrs (
        _: off:
        both [
          (
            B
            // {
              kid = fn (mkMerge [
                { description = "kid"; }
                (mkIf false off)
              ]);
            }
          )
        ]
      ) places;
      expected = builtins.mapAttrs (
        _: off:
        alike (
          nodesAt off (
            plain
            // {
              nodes = [
                "main"
                "main/kid"
              ];
            }
          )
        )
      ) places;
    };

    # the condition at the key
    test-a-nested-key-that-is-off = {
      expr =
        map
          (
            sub:
            both [
              B
              (fn { sub = mkIf false sub; })
            ]
          )
          [
            X
            { }.nope
            { nixos = X; }
          ];
      expected = builtins.genList (_: alike (nodesAt { sub = null; } plain)) 3;
    };

    # The class of a nested aspect is for who reads it. A host is given the aspect, and the nested one is known by its
    # name. Only the list of all nodes opens it with the loader, since a function there would stand in a list.
    test-a-nested-class-is-opened-by-who-reads-it = {
      expr =
        map
          (
            loaded:
            let
              f = of loaded [
                B
                (fn { sub.nixos = X; })
              ];
              a = f.r.config.aspects;
              hosts =
                genAspects.instancesFor f.cnf a
                  {
                    suppliers = { };
                    containment = { };
                    cuts = { };
                  }
                  {
                    uses = {
                      members = [ "main" ];
                      sources = { };
                    };
                    doesNot = {
                      members = [ "other" ];
                      sources = { };
                    };
                  };
              given =
                host: builtins.attrNames (builtins.deepSeq hosts.byNode.${host}.sites hosts.reaches.${host});
            in
            {
              uses = given "uses";
              doesNot = given "doesNot";
              main = m.classMarker a.main.nixos;
              known = (genAspects.projectionFacts f.cnf a).nodeIdOf ? "main/sub";
              toItsReader =
                (builtins.tryEval (
                  m.classMarker
                    (of loaded [
                      B
                      (fn { sub.nixos = throw "mine"; })
                    ]).r.config.aspects.main.sub.nixos
                )).success;
            }
          )
          [
            true
            false
          ];
      expected = builtins.genList (_: {
        uses = [ ];
        doesNot = [ ];
        main = "B";
        known = true;
        toItsReader = false;
      }) 2;
    };

    # What is written by hand at the table's name is judged as soon as the graph asks for it: the graph says that the
    # key does not open, to everybody who asks it.
    test-what-is-written-by-hand-at-the-table-is-said-by-the-graph = {
      expr =
        map
          (
            lambdas:
            let
              f = of true [
                B
                { inherit lambdas; }
              ];
            in
            map (e: { inherit (e) at kind; })
              (genAspects.projectionFacts f.cnf f.r.config.aspects).treeEdgesOf.main
          )
          [
            { nixos.marker = "L"; }
            { x.fn = inner; }
            { }
          ];
      expected =
        let
          said = [
            {
              at = "main/lambdas";
              kind = "unknown";
            }
          ];
        in
        [
          said
          said
          [ ]
        ];
    };

    # What holds is searched, and its closure registered and served.
    test-a-closure-under-a-condition-that-holds-is-served = {
      expr =
        map
          (
            defs:
            let
              f = of true defs;
            in
            {
              registered = builtins.length (m.registered f.r.config.lambdas);
              fired = map (n: m.classMarker (f.fire m.ctx n).nixos) (m.guardsIn f.r.config.aspects.main);
            }
          )
          [
            [
              B
              (fn (mkIf true { includes = [ inner ]; }))
            ]
            [
              B
              ({ config, ... }: mkIf (config.name == "main") { includes = [ inner ]; })
            ]
            [
              B
              (fn (mkMerge [
                { includes = [ inner ]; }
                (mkIf false { description = X; })
              ]))
            ]
          ];
      expected = builtins.genList (_: {
        registered = 1;
        fired = [ "T-x" ];
      }) 3;
    };

    # A finished aspect handed on beside another definition brings the table of its closures with it.
    test-the-closures-of-a-finished-aspect-come-with-it = {
      expr =
        let
          f = m.framework {
            modules = [
              {
                key = "a";
                config.aspects.main = fn { includes = [ inner ]; };
              }
              {
                key = "b";
                imports = [
                  ({ config, ... }: {
                    aspects.again = config.aspects.main // {
                      description = "again";
                    };
                  })
                ];
              }
              {
                key = "c";
                config.aspects.again = fn { includes = [ inner ]; };
              }
            ];
          };
          fired = name: map (n: m.classMarker (f.fire m.ctx n).nixos) (m.guardsIn f.r.config.aspects.${name});
        in
        {
          main = fired "main";
          again = fired "again";
          registered = builtins.length (m.registered f.r.config.lambdas);
        };
      expected = {
        main = [ "T-x" ];
        again = [
          "T-x"
          "T-x"
        ];
        registered = 2;
      };
    };
  };
}
