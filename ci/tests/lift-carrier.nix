# A CLASS-KEY CLOSURE'S LIFTED NODE STANDS IN A CARRIER OF ITS OWN, NOT IN `includes` (den-hoag-0f82s,
# specs/0f82s-classkey-lift-carrier-v0.3.md §3a). The loader writes each definition's lifted nodes into
# the mounted table under gen-aspects' `liftCarrierKey`, keyed by class; gen-aspects reads them into
# `includes` as a definition of their own module at default order, so an author's priority on
# `includes` ranks authored content only, and the loader's has-lift bit (`hasLiftOf`) confines that
# read to aspects a lift can stand in. Every cell reads the real route (`_fixtures/lift-harness.nix`):
# loader, aspect type, `instancesFor`, gen-delivery `project`.
#
# RED at gen-rules f7a3dde (gen-aspects c15649c, gen-merge cd48bff9), main's value beside each target:
#   T1   the five witnesses deliver `Q` / `C` / `Q` / `C` / `S`: one half of the content lost;
#   T2c  forceThenLift's `includes` is `[q]`, its lifts lost;
#   T9   vabng's shape delivers `[]` at homeManager;
#   T10  there is no carrier (`absent`);
#   T11  forceBesideLift `Q`, defaultBesideLift `C1`, nonLoaderForce `R`, nestedForceInc `[q]`.
# Every other cell holds main's value: order, demand, registrations and the controls.
{ ... }@args:
let
  h = import ./_fixtures/lift-harness.nix args;
  hNull = import ./_fixtures/lift-harness.nix (args // { useBit = false; });
  inherit (h)
    M
    R
    ck
    try
    run
    inc
    q
    r
    clo
    sta
    mk
    one
    two
    cfgOf
    deliverK
    ;
  c1 = mk "C" "1";
  c2 = mk "C" "2";
  c3 = mk "C" "3";
  shapes = {
    ctl-one-plain-closure = one [ q ] clo;
    ctl-one-plain-static = one [ q ] sta;
    two-plain-closure = two [ q ] clo;
    one-force-closure = one (M.mkForce [ q ]) clo;
    one-default-closure = one (M.mkDefault [ q ]) clo;
    two-force-closure = two (M.mkForce [ q ]) clo;
    two-default-closure = two (M.mkDefault [ q ]) clo;
    two-default-static = two (M.mkDefault [ q ]) sta;
  };
  classOrdMods = [
    {
      aspects.main = {
        nixos = mk "N" "1";
        homeManager = mk "H" "1";
      };
    }
    {
      aspects.main = {
        nixos = mk "N" "2";
        homeManager = mk "H" "2";
      };
    }
  ];
  classOrdMixMods = [
    {
      aspects.main = {
        includes = [ q ];
        nixos = mk "N" "1";
        homeManager = mk "H" "1";
      };
    }
    {
      aspects.main = {
        nixos = mk "N" "2";
        homeManager.marks = [ "Hs" ];
      };
    }
  ];
  cell = mods: {
    inc = inc mods;
    delivered = run mods;
  };
  inl = {
    description = "inl";
    nixos = clo;
  };
  # the includes of the element at index 1 of `main.includes`, or of `main.child.includes`
  elemInc =
    sel: mods: try (map h.idOf (builtins.elemAt (sel (cfgOf mods).aspects.main).includes 1).includes);
  bit = mods: p: try ((h.bitOf (h.loaded mods)) p);
  sites = ids: map (id: (builtins.fromJSON (builtins.fromJSON id).declared.site)) ids;
in
{
  flake.tests.lift-carrier = {
    # T1: the five loss witnesses deliver both halves; the controls are main's
    test-t1-the-loss-witnesses-deliver-both-halves = {
      expr = builtins.mapAttrs (_: run) shapes;
      expected = {
        ctl-one-plain-closure = [
          "Q"
          "C"
        ];
        ctl-one-plain-static = [
          "Q"
          "S"
        ];
        two-plain-closure = [
          "Q"
          "C"
        ];
        one-force-closure = [
          "Q"
          "C"
        ];
        one-default-closure = [
          "Q"
          "C"
        ];
        two-force-closure = [
          "Q"
          "C"
        ];
        two-default-closure = [
          "Q"
          "C"
        ];
        two-default-static = [
          "Q"
          "S"
        ];
      };
    };

    # T1 again with no bit supplied: the type reads the carrier everywhere, with the same answer
    test-t1-without-the-bit-is-the-same = {
      expr = builtins.mapAttrs (_: hNull.run) shapes;
      expected = builtins.mapAttrs (_: run) shapes;
    };

    # T2a: authored elements in authored order, then the definition's lifted node; an authored element's
    # key is its declaration address, main's where its `includes` is written unwrapped
    test-t2a-includes-element-by-element = {
      expr = {
        ids = builtins.mapAttrs (_: inc) shapes;
        authoredKey = try (
          map (e: e.key) (
            builtins.filter (e: !(e.__guard or false)) (cfgOf (one [ q ] clo)).aspects.main.includes
          )
        );
      };
      expected = {
        ids = {
          ctl-one-plain-closure = [
            "q"
            "L"
          ];
          ctl-one-plain-static = [ "q" ];
          two-plain-closure = [
            "q"
            "L"
          ];
          one-force-closure = [
            "q"
            "L"
          ];
          one-default-closure = [
            "q"
            "L"
          ];
          two-force-closure = [
            "q"
            "L"
          ];
          two-default-closure = [
            "q"
            "L"
          ];
          two-default-static = [ "q" ];
        };
        authoredKey = [ "main/includes/[\"a:4\",\"imports\",0,\"aspects\",\"main\",\"includes\",0]" ];
      };
    };

    # T2b: the aspect keeps main's nine names; the carrier lives in the mounted table
    test-t2b-the-aspect-keeps-its-shape = {
      expr = try (builtins.attrNames (cfgOf (one [ q ] clo)).aspects.main);
      expected = [
        "description"
        "homeManager"
        "id_hash"
        "includes"
        "key"
        "lambdas"
        "meta"
        "name"
        "nixos"
      ];
    };

    # T2c: multi-definition order is main's, `includes` and delivered; forceThenLift keeps its lifts
    test-t2c-multi-definition-order-is-mains = {
      expr = builtins.mapAttrs (_: cell) {
        t2c = [
          {
            aspects.main = {
              includes = [ q ];
              nixos = c1;
            };
          }
          {
            aspects.main = {
              includes = [ r ];
              nixos = c2;
            };
          }
        ];
        liftOnlyBetween = [
          { aspects.main.includes = [ q ]; }
          { aspects.main.nixos = c2; }
          { aspects.main.includes = [ r ]; }
        ];
        defaultThenLift = [
          {
            aspects.main = {
              includes = M.mkDefault [ q ];
              nixos = c1;
            };
          }
          {
            aspects.main = {
              includes = [ r ];
              nixos = c2;
            };
          }
          { aspects.main.nixos = c3; }
        ];
        beforeTwo = [
          {
            aspects.main = {
              includes = [ q ];
              nixos = c1;
            };
          }
          {
            aspects.main = {
              includes = M.mkBefore [ r ];
              nixos = c2;
            };
          }
        ];
        classOrd = classOrdMods;
        forceThenLift = [
          {
            aspects.main = {
              includes = M.mkForce [ q ];
              nixos = c1;
            };
          }
          {
            aspects.main = {
              includes = [ r ];
              nixos = c2;
            };
          }
        ];
      };
      expected = {
        t2c = {
          inc = [
            "q"
            "L"
            "r"
            "L"
          ];
          delivered = [
            "R"
            "Q"
            "C2"
            "C1"
          ];
        };
        liftOnlyBetween = {
          inc = [
            "q"
            "L"
            "r"
          ];
          delivered = [
            "R"
            "Q"
            "C2"
          ];
        };
        defaultThenLift = {
          inc = [
            "L"
            "r"
            "L"
            "L"
          ];
          delivered = [
            "R"
            "C3"
            "C2"
            "C1"
          ];
        };
        beforeTwo = {
          inc = [
            "r"
            "q"
            "L"
            "L"
          ];
          delivered = [
            "Q"
            "R"
            "C2"
            "C1"
          ];
        };
        classOrd = {
          inc = [
            "L"
            "L"
            "L"
            "L"
          ];
          delivered = [
            "N2"
            "N1"
          ];
        };
        forceThenLift = {
          inc = [
            "q"
            "L"
            "L"
          ];
          delivered = [
            "Q"
            "C2"
            "C1"
          ];
        };
      };
    };

    # T2d: the registration table is main's, its records by site; the carrier stays out of it, and
    # the aspect's own table outside the carrier is empty
    test-t2d-registrations-are-mains = {
      expr = {
        counts = builtins.mapAttrs (_: m: try (builtins.length (R.registrations (cfgOf m).lambdas))) shapes;
        classOrd = try (sites (R.registrations (cfgOf classOrdMods).lambdas));
        own = builtins.mapAttrs (
          _: m: try (builtins.attrNames (removeAttrs (cfgOf m).aspects.main.lambdas [ ck ]))
        ) (shapes // { classOrd = classOrdMods; });
      };
      expected = {
        counts = {
          ctl-one-plain-closure = 1;
          ctl-one-plain-static = 0;
          two-plain-closure = 1;
          one-force-closure = 1;
          one-default-closure = 1;
          two-force-closure = 1;
          two-default-closure = 1;
          two-default-static = 0;
        };
        classOrd = [
          [
            "p:1"
            [
              "aspects"
              "main"
              "homeManager"
            ]
          ]
          [
            "p:1"
            [
              "aspects"
              "main"
              "nixos"
            ]
          ]
          [
            "p:2"
            [
              "aspects"
              "main"
              "homeManager"
            ]
          ]
          [
            "p:2"
            [
              "aspects"
              "main"
              "nixos"
            ]
          ]
        ];
        own = {
          ctl-one-plain-closure = [ ];
          ctl-one-plain-static = [ ];
          two-plain-closure = [ ];
          one-force-closure = [ ];
          one-default-closure = [ ];
          two-force-closure = [ ];
          two-default-closure = [ ];
          two-default-static = [ ];
          classOrd = [ ];
        };
      };
    };

    # T2e: a lifted node is keyed by its declaring module, an ordinal in the aspect's own tree. A module
    # declaring the same aspect inserted before it moves the key, as it moves main's anchor (`a:4` →
    # `a:5`); a module declaring only another aspect leaves it where it was, where main's anchor moves
    # for any module inserted before (measured at build time). The key's stability is 42j86's.
    test-t2e-lifted-keys-are-keyed-by-their-declaring-module = {
      expr =
        let
          locs =
            mods:
            try (
              map (e: e.meta.loc) (builtins.filter (e: e.__guard or false) (cfgOf mods).aspects.main.includes)
            );
          plain = locs classOrdMods;
        in
        {
          distinct = builtins.length (
            builtins.attrNames (
              builtins.listToAttrs (
                map (l: {
                  name = builtins.toJSON l;
                  value = null;
                }) plain
              )
            )
          );
          sameAspectBefore = plain != locs ([ { aspects.main.description = "u"; } ] ++ classOrdMods);
          otherAspectBefore = plain != locs ([ { aspects.unrelated.description = "u"; } ] ++ classOrdMods);
        };
      expected = {
        distinct = 4;
        sameAspectBefore = true;
        otherAspectBefore = false;
      };
    };

    # T4 (with P2 and P3): main's demand. A throwing class value is forced where main's lowered
    # `includes` forced it, and nowhere else; reading an aspect's table forces no class value; an
    # aspect whose bit is false never reads its table
    test-t4-demand-is-mains = {
      expr = {
        spinePoison = try (
          builtins.length (cfgOf [ { aspects.other.nixos = throw "POISON-spine"; } ]).aspects.other.includes
        );
        spinePoisonTwin = try (
          builtins.length (cfgOf [ { aspects.other.nixos = sta; } ]).aspects.other.includes
        );
        spineClosure = try (
          builtins.length (cfgOf [ { aspects.other.nixos = clo; } ]).aspects.other.includes
        );
        w7-unreached = run [
          { aspects.main.includes = [ q ]; }
          { aspects.other.nixos = throw "POISON-7w0kn"; }
        ];
        w7-twin = run [
          { aspects.main.includes = [ q ]; }
          { aspects.other.nixos = sta; }
        ];
        kg-unsel-closure = run [
          {
            aspects.main = {
              includes = [ q ];
              nixos = { spool, ... }: throw "POISON-kg-unsel";
            };
          }
        ];
        ctl-poison-reached = run [ { aspects.main.nixos = throw "POISON-ctl"; } ];
        throwingClassUnreached = run [
          { aspects.main.includes = [ q ]; }
          { aspects.other.nixos = { thimble, ... }: throw "POISON-r2"; }
        ];
        # P2: the registration table beside an unreached aspect whose class value throws at WHNF
        p2Registrations = try (
          R.registrations
            (cfgOf [
              { aspects.main.includes = [ q ]; }
              { aspects.other.nixos = throw "POISON-p2"; }
            ]).lambdas
        );
        p2RegistrationsClosure = try (
          map (id: (builtins.fromJSON (builtins.fromJSON id).declared.site)) (
            R.registrations
              (cfgOf [
                { aspects.main.includes = [ q ]; }
                { aspects.other.nixos = { thimble, ... }: throw "POISON-p2c"; }
              ]).lambdas
          )
        );
        p2Table = try (
          builtins.attrNames (
            removeAttrs
              (cfgOf [
                { aspects.main.includes = [ q ]; }
                { aspects.main.nixos = throw "POISON-p2t"; }
              ]).aspects.main.lambdas
              [ ck ]
          )
        );
        # P3: a poisoned table (an entry the mount refuses), then the includes spine
        p3Free = try (
          builtins.length
            (cfgOf [
              {
                aspects.main = {
                  includes = [ q ];
                  lambdas.bogus = 1;
                };
              }
            ]).aspects.main.includes
        );
        p3Lift = try (
          builtins.length
            (cfgOf [
              {
                aspects.main = {
                  includes = [ q ];
                  nixos = clo;
                  lambdas.bogus = 1;
                };
              }
            ]).aspects.main.includes
        );
      };
      expected = {
        spinePoison = "THROW";
        spinePoisonTwin = 0;
        spineClosure = 1;
        w7-unreached = "THROW";
        w7-twin = [ "Q" ];
        kg-unsel-closure = [ "Q" ];
        ctl-poison-reached = "THROW";
        throwingClassUnreached = [ "Q" ];
        p2Registrations = "THROW";
        p2RegistrationsClosure = [
          [
            "p:2"
            [
              "aspects"
              "other"
              "nixos"
            ]
          ]
        ];
        p2Table = [ ];
        p3Free = 1;
        p3Lift = 2;
      };
    };

    # T5: per class, the delivered order is main's
    test-t5-delivered-order-per-class = {
      expr = {
        classOrd = try {
          nixos = deliverK "nixos" classOrdMods;
          homeManager = deliverK "homeManager" classOrdMods;
        };
        classOrdMix = try {
          nixos = deliverK "nixos" classOrdMixMods;
          homeManager = deliverK "homeManager" classOrdMixMods;
        };
      };
      expected = {
        classOrd = {
          nixos = [
            "N2"
            "N1"
          ];
          homeManager = [
            "H2"
            "H1"
          ];
        };
        classOrdMix = {
          nixos = [
            "Q"
            "N2"
            "N1"
          ];
          homeManager = [
            "Hs"
            "H1"
          ];
        };
      };
    };

    # T6 (open item O2): an authored guard-record definition beside a loader definition holding a lift.
    # The carrier's fired content carries the lifted node, which gen-delivery refuses by name inside
    # fired content, as main does; nothing is dropped silently. The target `[ Q G C ]` needs the instance
    # relation to place a door node inside fired content. The static twin is main's.
    test-t6-a-guard-beside-a-lift-refuses-as-main-does = {
      expr = {
        lifted = run [
          {
            aspects.main = {
              includes = [ q ];
              nixos = clo;
            };
          }
          { aspects.main = h.gv.vocab.always { nixos.marks = [ "G" ]; }; }
        ];
        static = run [
          {
            aspects.main = {
              includes = [ q ];
              nixos = sta;
            };
          }
          { aspects.main = h.gv.vocab.always { nixos.marks = [ "G" ]; }; }
        ];
      };
      expected = {
        lifted = "THROW";
        static = [
          "Q"
          "G"
          "S"
        ];
      };
    };

    # T9: vabng's shape, one definition through the loader, no framework pre-lift
    test-t9-vabngs-shape-delivers = {
      expr = {
        homeManager = try (
          deliverK "homeManager" [
            {
              aspects.main = {
                includes = M.mkForce [ q ];
                homeManager = { thimble, ... }: { marks = [ "V" ]; };
              };
            }
          ]
        );
        nixos = try (
          deliverK "nixos" [
            {
              aspects.main = {
                includes = M.mkForce [ q ];
                homeManager = { thimble, ... }: { marks = [ "V" ]; };
              };
            }
          ]
        );
      };
      expected = {
        homeManager = [ "V" ];
        nixos = [ "Q" ];
      };
    };

    # T10: the carrier is class-keyed, each class's nodes in definition order
    test-t10-the-carrier-is-class-keyed = {
      expr = try (
        let
          c = (cfgOf classOrdMods).aspects.main.lambdas.${ck} or { absent = [ ]; };
        in
        builtins.mapAttrs (
          _: map (n: builtins.head (builtins.fromJSON (builtins.fromJSON n.body.id).declared.site))
        ) c
      );
      expected = {
        homeManager = [
          "p:1"
          "p:2"
        ];
        nixos = [
          "p:1"
          "p:2"
        ];
      };
    };

    # T11 (a): the bit is derived across contributions, priorities and conditionals
    test-t11a-the-bit-across-contributions = {
      expr = builtins.mapAttrs (_: cell) {
        mkIfTrue = [
          {
            aspects.main = {
              includes = M.mkIf true [ q ];
              nixos = c1;
            };
          }
          { aspects.main.includes = [ r ]; }
        ];
        mkIfFalse = [
          {
            aspects.main = {
              includes = M.mkIf false [ q ];
              nixos = c1;
            };
          }
          { aspects.main.includes = [ r ]; }
        ];
        wrappedAspect = [
          {
            aspects.main = M.mkIf true {
              includes = [ q ];
              nixos = c1;
            };
          }
        ];
        forceBesideLift = [
          { aspects.main.includes = M.mkForce [ q ]; }
          { aspects.main.nixos = c1; }
        ];
        defaultBesideLift = [
          { aspects.main.includes = M.mkDefault [ q ]; }
          { aspects.main.nixos = c1; }
        ];
        beforeBesideLift = [
          { aspects.main.includes = M.mkBefore [ q ]; }
          {
            aspects.main = {
              includes = [ r ];
              nixos = c1;
            };
          }
        ];
      };
      expected = {
        mkIfTrue = {
          inc = [
            "q"
            "L"
            "r"
          ];
          delivered = [
            "R"
            "Q"
            "C1"
          ];
        };
        mkIfFalse = {
          inc = [
            "L"
            "r"
          ];
          delivered = [
            "R"
            "C1"
          ];
        };
        wrappedAspect = {
          inc = [
            "q"
            "L"
          ];
          delivered = [
            "Q"
            "C1"
          ];
        };
        forceBesideLift = {
          inc = [
            "q"
            "L"
          ];
          delivered = [
            "Q"
            "C1"
          ];
        };
        defaultBesideLift = {
          inc = [
            "q"
            "L"
          ];
          delivered = [
            "Q"
            "C1"
          ];
        };
        beforeBesideLift = {
          inc = [
            "q"
            "r"
            "L"
          ];
          delivered = [
            "R"
            "Q"
            "C1"
          ];
        };
      };
    };

    # T11 (b): a raw `includes` definition beside loader ones never sets the bit and never hides a lift
    test-t11b-non-loader-definitions = {
      expr = {
        nonLoaderBeside = {
          inc =
            h.incWith
              [ { aspects.main.includes = [ r ]; } ]
              [
                {
                  aspects.main = {
                    includes = [ q ];
                    nixos = c1;
                  };
                }
              ];
          delivered =
            h.runWith
              [ { aspects.main.includes = [ r ]; } ]
              [
                {
                  aspects.main = {
                    includes = [ q ];
                    nixos = c1;
                  };
                }
              ];
        };
        nonLoaderForce =
          h.runWith
            [ { aspects.main.includes = M.mkForce [ r ]; } ]
            [
              {
                aspects.main = {
                  includes = [ q ];
                  nixos = c1;
                };
              }
            ];
        nonLoaderOnly = h.runWith [ { aspects.main.includes = [ r ]; } ] [ ];
      };
      expected = {
        nonLoaderBeside = {
          inc = [
            "r"
            "q"
            "L"
          ];
          delivered = [
            "Q"
            "R"
            "C1"
          ];
        };
        nonLoaderForce = [
          "R"
          "C1"
        ];
        nonLoaderOnly = [ "R" ];
      };
    };

    # T11 (d): a bit that omits a lift drops it silently, and only a cell that delivers a lift sees it
    test-t11d-an-omitted-bit-drops-silently = {
      expr =
        let
          hp = import ./_fixtures/lift-harness.nix (args // { bitOverride = _: false; });
        in
        {
          witness = hp.run (one (M.mkForce [ q ]) clo);
          control = hp.run (one [ q ] clo);
          mkIfTrue = hp.run [
            {
              aspects.main = {
                includes = M.mkIf true [ q ];
                nixos = c1;
              };
            }
            { aspects.main.includes = [ r ]; }
          ];
          spinePoison = hp.try (
            builtins.length
              (hp.cfgOf [ { aspects.other.nixos = throw "POISON-spine"; } ]).aspects.other.includes
          );
        };
      expected = {
        witness = [ "Q" ];
        control = [ "Q" ];
        mkIfTrue = [
          "R"
          "Q"
        ];
        spinePoison = 0;
      };
    };

    # T11 (e): a top-level module function makes the bit answer true everywhere, which is the identity
    # wherever no carrier stands
    test-t11e-a-top-level-module-function = {
      expr = {
        topFn = run [
          ({ config, ... }: {
            aspects.main = {
              includes = [ q ];
              nixos = clo;
            };
          })
        ];
        topFnPlainTwin = run [
          {
            aspects.main = {
              includes = [ q ];
              nixos = clo;
            };
          }
        ];
        conservativeBit =
          bit
            [
              ({ config, ... }: { aspects.other.description = "o"; })
              { aspects.main.includes = [ q ]; }
            ]
            [ "main" ];
        conservativeInc = inc [
          ({ config, ... }: { aspects.other.description = "o"; })
          { aspects.main.includes = [ q ]; }
        ];
      };
      expected = {
        topFn = [
          "Q"
          "C"
        ];
        topFnPlainTwin = [
          "Q"
          "C"
        ];
        conservativeBit = true;
        conservativeInc = [ "q" ];
      };
    };

    # T11 (f): an aspect-position module function is true at its path and below it
    test-t11f-an-aspect-position-module-function = {
      expr = {
        delivered = run [
          { aspects.main = { config, ... }: { nixos = clo; }; }
          { aspects.main.includes = [ q ]; }
        ];
        at =
          bit
            [
              { aspects.main = { config, ... }: { nixos = clo; }; }
              { aspects.main.includes = [ q ]; }
            ]
            [ "main" ];
        below = bit [ { aspects.main = { config, ... }: { nixos = clo; }; } ] [ "main" "child" ];
      };
      expected = {
        delivered = [
          "Q"
          "C"
        ];
        at = true;
        below = true;
      };
    };

    # T11 (h) and the sweep: a list-held aspect (an `includes` element, wrapped, nested, in a nested
    # child) answers true; `imports` inside inline content is a control main and the bit agree on
    test-t11h-list-held-aspects = {
      expr = {
        inlineLift = run [
          {
            aspects.main.includes = [
              q
              inl
            ];
          }
        ];
        inlineLiftInc = elemInc (a: a) [
          {
            aspects.main.includes = [
              q
              inl
            ];
          }
        ];
        wrappedIf = run [
          {
            aspects.main.includes = M.mkIf true [
              q
              inl
            ];
          }
        ];
        wrappedForce = run [
          {
            aspects.main.includes = M.mkForce [
              q
              inl
            ];
          }
        ];
        nestedInline = run [
          {
            aspects.main.includes = [
              q
              {
                description = "outer";
                includes = [ inl ];
              }
            ];
          }
        ];
        childInline = try (
          deliverK "nixos" [
            {
              aspects.main.child.includes = [
                q
                inl
              ];
            }
            { aspects.main.includes = [ "main/child" ]; }
          ]
        );
        childInlineInc = elemInc (a: a.child) [
          {
            aspects.main.child.includes = [
              q
              inl
            ];
          }
        ];
        importsInInline = run [
          {
            aspects.main.includes = [
              q
              {
                description = "imp";
                imports = [ { nixos = clo; } ];
              }
            ];
          }
        ];
        nestedForceInc = try (
          map h.idOf
            (cfgOf [
              {
                aspects.main.child = {
                  includes = M.mkForce [ q ];
                  nixos = clo;
                };
              }
            ]).aspects.main.child.includes
        );
        nestedPlainInc = try (
          map h.idOf
            (cfgOf [
              {
                aspects.main.child = {
                  includes = [ q ];
                  nixos = clo;
                };
              }
            ]).aspects.main.child.includes
        );
        noLift = run [
          {
            aspects.main.includes = [
              q
              {
                description = "s";
                nixos.marks = [ "S" ];
              }
            ];
          }
        ];
      };
      expected = {
        inlineLift = [
          "Q"
          "C"
        ];
        inlineLiftInc = [ "L" ];
        wrappedIf = [
          "Q"
          "C"
        ];
        wrappedForce = [
          "Q"
          "C"
        ];
        nestedInline = [
          "Q"
          "C"
        ];
        childInline = [
          "Q"
          "C"
        ];
        childInlineInc = [ "L" ];
        importsInInline = [
          "C"
          "Q"
        ];
        nestedForceInc = [
          "q"
          "L"
        ];
        nestedPlainInc = [
          "q"
          "L"
        ];
        noLift = [
          "S"
          "Q"
        ];
      };
    };

    # T7: carried unchanged (the arm-B scout's probe2 cells over the mounted fixture, firing through the
    # door): cross-module closures at one class key, a closure beside a static value, a door output
    # holding a class-key closure, conditional and lazy class closures, and the fixture's own order
    test-t7-carried-unchanged =
      let
        mf = import ./_fixtures/mounted.nix args;
        mark =
          v:
          (M.evalModuleTree { } [
            {
              options.marker = M.mkOption {
                type = M.types.str;
                default = "none";
              };
            }
            { config._module.args.pkgs = "P"; }
            v
          ]).config.marker;
        flat =
          v:
          if builtins.isList v then
            builtins.concatMap flat v
          else if (v._type or null) == "merge" then
            builtins.concatMap flat v.contents
          else if (v._type or null) == "if" then
            (if v.condition then flat v.content else [ ])
          else
            [ v ];
        ctx = {
          thimble = "x";
          bobbin = "b";
        };
        deliver =
          f: a:
          if mf.isGuard a then
            (
              let
                o = f.fire ctx a;
              in
              if o == null then [ ] else deliver f o
            )
          else
            let
              c = a.nixos or null;
              own = builtins.filter (x: x != "none") (if c == null || c == { } then [ ] else [ (mark c) ]);
              is = flat (a.includes or [ ]);
              fired = builtins.concatMap (
                n:
                let
                  o = f.fire ctx n;
                in
                if o == null then [ ] else deliver f o
              ) (builtins.filter mf.isGuard is);
              plain = builtins.concatMap (deliver f) (
                builtins.filter (x: builtins.isAttrs x && !(mf.isGuard x)) is
              );
            in
            own ++ fired ++ plain;
        runU =
          modules:
          try (
            let
              f = mf.framework { inherit modules; };
            in
            deliver f f.r.config.aspects.main
          );
        runS =
          modules:
          let
            x = runU modules;
          in
          if builtins.isList x then builtins.sort builtins.lessThan x else x;
        qm.nixos.marker = "Q";
        cb = { bobbin, ... }: { marker = "C-${bobbin}"; };
        dt = { thimble, ... }: { marker = "D-${thimble}"; };
        st.marker = "S";
      in
      {
        expr = {
          cross-two-closures = runS [
            { aspects.main.nixos = cb; }
            { aspects.main.nixos = dt; }
          ];
          cross-closure-static = runS [
            { aspects.main.nixos = cb; }
            { aspects.main.nixos = st; }
          ];
          door-plain = runS [
            {
              aspects.main.includes = [
                ({ thimble, ... }: {
                  includes = [ qm ];
                  nixos = cb;
                })
              ];
            }
          ];
          door-static = runS [ { aspects.main.includes = [ ({ thimble, ... }: { nixos = st; }) ]; } ];
          cond-true = runS [ { aspects.main.nixos = M.mkIf true cb; } ];
          cond-false = runS [
            {
              aspects.main = {
                includes = [ qm ];
                nixos = M.mkIf false cb;
              };
            }
          ];
          lazy-unselected = runS [
            {
              aspects.main = {
                includes = [ qm ];
                nixos = { spool, ... }: throw "POISON-fn";
              };
            }
          ];
          lazy-unreached = runS [
            { aspects.main.includes = [ qm ]; }
            { aspects.other.nixos = throw "POISON-unreached"; }
          ];
          order-one = runU [
            {
              aspects.main = {
                includes = [ qm ];
                nixos = cb;
              };
            }
          ];
          order-two = runU [
            { aspects.main.nixos = cb; }
            { aspects.main.includes = [ qm ]; }
          ];
        };
        # main's values, measured at f7a3dde: `cond-true`, `cond-false` and `lazy-unselected` refuse there
        # too (this fixture's `deliver` forces every class value it meets)
        expected = {
          cross-two-closures = [
            "C-b"
            "D-x"
          ];
          cross-closure-static = [
            "C-b"
            "S"
          ];
          door-plain = [
            "C-b"
            "Q"
          ];
          door-static = [ "S" ];
          cond-true = "THROW";
          cond-false = "THROW";
          lazy-unselected = "THROW";
          lazy-unreached = [ "Q" ];
          order-one = [
            "C-b"
            "Q"
          ];
          order-two = [
            "C-b"
            "Q"
          ];
        };
      };

    # the bit itself: the root prefix and a list position are true (the root first, so `tail [ ]` is
    # never asked); an attrset path answers whether a carrier there holds a node
    test-the-bit-at-each-position = {
      expr = {
        root = bit [ ] [ ];
        listHeld = bit [ ] [ "main" "includes" 0 ];
        noClassKey = bit [ { aspects.main.includes = [ q ]; } ] [ "main" ];
        lift =
          bit
            [
              {
                aspects.main = {
                  includes = [ q ];
                  nixos = clo;
                };
              }
            ]
            [ "main" ];
        static =
          bit
            [
              {
                aspects.main = {
                  includes = [ q ];
                  nixos = sta;
                };
              }
            ]
            [ "main" ];
        underFalse = bit [ { aspects.main = M.mkIf false { nixos = clo; }; } ] [ "main" ];
        child = bit [ { aspects.main.child.nixos = clo; } ] [ "main" "child" ];
        absent = bit [ { aspects.main.nixos = clo; } ] [ "other" ];
      };
      expected = {
        root = true;
        listHeld = true;
        noClassKey = false;
        lift = true;
        static = false;
        underFalse = false;
        child = true;
        absent = false;
      };
    };
  };
}
