# WHERE A FUNCTION WRITTEN AT A CLASS KEY STANDS IN ITS ASPECT'S `includes` (den-hoag-0f82s). The loader lowers it to a
# door node. The node is content of the aspect, not something its author listed: no priority on `includes` drops it, it
# outranks no default, and it stands after the elements of the definition it was written in. Where none of those is
# left it stands before every element, as nixpkgs reads an aspect's own content before what it includes.
#
# `a`, `b`, `c` are listed by name, `[h]` is the node of the class function marked `h`.
# RED at gen-rules eab358e8 with gen-aspects 871326bb: every cell but those marked CONTROL.
{ genAspects, genMerge, ... }@args:
let
  s1 = import ./_fixtures/mounted.nix args;
  inherit (s1)
    framework
    isGuard
    classMarker
    ctx
    ;
  inherit (genMerge)
    mkAfter
    mkBefore
    mkDefault
    mkForce
    mkIf
    mkMerge
    mkOrder
    mkOverride
    ;
  fn = marker: { thimble, ... }: { inherit marker; };
  F = marker: { nixos = fn marker; };
  P = marker: { nixos.marker = marker; };
  I = includes: { inherit includes; };
  mod = body: { config, ... }: body;
  at =
    defs:
    framework {
      modules = [
        {
          aspects = {
            a = P "a";
            b = P "b";
            c = P "c";
          };
        }
      ]
      ++ map (d: { aspects.main = d; }) defs;
    };
  # a class value fired by hand keeps the condition it was written under
  markerOf = v: classMarker (if (v._type or null) == "if" then v.content else v);
  name =
    f: x:
    if builtins.isString x then
      x
    else if isGuard x then
      "[${markerOf (f.fire ctx x).nixos}]"
    # one that fired inside the result that held it
    else if !(x ? includes) then
      "[${markerOf x.nixos}]"
    else
      "(${builtins.concatStringsSep " " (map (name f) x.includes)})";
  show = f: v: builtins.concatStringsSep " " (map (name f) (v.includes or [ ]));
  list =
    defs:
    let
      f = at defs;
    in
    show f f.r.config.aspects.main;
  # the same with no guard among the definitions
  settled =
    pick: defs:
    let
      f = at defs;
    in
    show f (pick f.r.config.aspects.main);
  # the aspect holds a guard: fired, then read at `pick`
  fired =
    pick: defs:
    let
      f = at defs;
    in
    show f (pick (f.fire ctx f.r.config.aspects.main));
  all = builtins.mapAttrs (_: list);
  threw = x: !(builtins.tryEval (builtins.deepSeq x x)).success;
  idsOf =
    defs: map (n: n.meta.loc) (builtins.filter isGuard (at defs).r.config.aspects.main.includes);
in
{
  flake.tests.lifted-place = {
    test-no-priority-on-includes-drops-it = {
      expr = all {
        sameDefinition = [ (F "h" // I (mkForce [ "a" ])) ];
        otherDefinition = [
          (F "h")
          (I (mkForce [ "a" ]))
        ];
        otherFirst = [
          (I (mkForce [ "a" ]))
          (F "h")
        ];
        moduleFunction = [
          (F "h")
          (mod (I (mkForce [ "a" ])))
        ];
        returnedImport = [
          (F "h")
          (mod { imports = [ (I (mkForce [ "a" ])) ]; })
        ];
        empty = [
          (F "h")
          (I (mkForce [ ]))
        ];
        override60 = [
          (F "h")
          (I (mkOverride 60 [ "a" ]))
        ];
        stacked = [
          (F "h")
          (I (mkForce (mkBefore [ "a" ])))
        ];
        merged = [
          (F "h")
          (I (mkMerge [
            (mkForce [ "a" ])
            [ "b" ]
          ]))
        ];
        two = [
          (F "h" // I [ "b" ])
          (F "k")
          (I (mkForce [ "a" ]))
        ];
        wholeConfiguration = [
          (I [ "a" ])
          (mod { config = mkForce (F "h"); })
        ];
      };
      expected = {
        sameDefinition = "a [h]";
        otherDefinition = "[h] a";
        otherFirst = "[h] a";
        moduleFunction = "[h] a";
        returnedImport = "[h] a";
        empty = "[h]";
        override60 = "[h] a";
        stacked = "[h] a";
        merged = "[h] a";
        two = "[h] [k] a";
        wholeConfiguration = "[h] a";
      };
    };

    test-it-outranks-no-default = {
      expr = all {
        sameDefinition = [ (F "h" // I (mkDefault [ "a" ])) ];
        otherDefinition = [
          (F "h")
          (I (mkDefault [ "a" ]))
        ];
        plainContent = [
          (P "p")
          (I (mkDefault [ "a" ]))
        ];
        moduleFunction = [
          (P "p")
          (mod (I (mkDefault [ "a" ])))
        ];
        twoDefaults = [
          (F "h" // I (mkDefault [ "a" ]))
          (F "k" // I (mkDefault [ "b" ]))
        ];
        # a default loses to a list someone wrote
        beaten = [
          (F "h" // I (mkDefault [ "a" ]))
          (I [ "b" ])
        ];
      };
      expected = {
        sameDefinition = "a [h]";
        otherDefinition = "[h] a";
        plainContent = "a";
        moduleFunction = "a";
        twoDefaults = "a [h] b [k]";
        beaten = "[h] b";
      };
    };

    # CONTROL: where nothing was lost, the list is the one it always was
    test-it-stands-after-its-own-definitions-list = {
      expr = all {
        one = [ (F "h" // I [ "a" ]) ];
        between = [
          (I [ "a" ])
          (F "h")
          (I [ "b" ])
        ];
        each = [
          (F "h" // I [ "a" ])
          (F "k" // I [ "b" ])
        ];
        before = [
          (F "h" // I [ "a" ])
          (F "k" // I (mkBefore [ "b" ]))
        ];
        after = [
          (I (mkAfter [ "a" ]))
          (F "h")
          (I [ "b" ])
        ];
        order = [
          (F "h" // I (mkOrder 1200 [ "a" ]))
          (F "k" // I [ "b" ])
          (I (mkBefore [ "c" ]))
        ];
        conditions = [
          (F "h" // I (mkIf false [ "a" ]))
          (F "k" // I (mkIf true [ "b" ]))
        ];
        merge = [
          (
            F "h"
            // I (mkMerge [
              (mkBefore [ "a" ])
              [ "b" ]
            ])
          )
          (I [ "c" ])
        ];
        droppedElement = [
          (
            F "h"
            // I [
              (mkIf false "a")
              "b"
            ]
          )
          (I [ "c" ])
        ];
        definitions = [
          {
            nixos = mkMerge [
              (fn "h")
              (fn "k")
            ];
            includes = [ "a" ];
          }
          (I [ "b" ])
        ];
      };
      expected = {
        one = "a [h]";
        between = "[h] a b";
        each = "a [h] b [k]";
        before = "b a [h] [k]";
        after = "[h] b a";
        order = "c [h] b [k] a";
        conditions = "[h] b [k]";
        merge = "a b [h] c";
        droppedElement = "b [h] c";
        definitions = "a [h] [k] b";
      };
    };

    # Every node has an address of its own: with one address for all, or one per definition and class, two parts of one
    # list, or two functions in one definition, are one node, and one of them is not delivered. CONTROL on main.
    test-every-function-is-a-node-of-its-own = {
      expr =
        let
          count =
            xs:
            builtins.length (
              builtins.attrNames (
                builtins.listToAttrs (
                  map (x: {
                    name = builtins.toJSON x;
                    value = null;
                  }) xs
                )
              )
            );
          partIds =
            defs:
            builtins.concatMap (x: map (n: n.meta.loc) (builtins.filter isGuard x.includes))
              (at defs).r.config.aspects.main.includes;
        in
        {
          parts = list [
            (I [
              (F "h")
              (F "k")
            ])
          ];
          partIds = count (partIds [
            (I [
              (F "h")
              (F "k")
            ])
          ]);
          definitions = count (idsOf [
            (F "h")
            (F "k")
          ]);
          oneDefinition = count (idsOf [
            {
              nixos = mkMerge [
                (fn "h")
                (fn "k")
              ];
            }
          ]);
        };
      expected = {
        parts = "([h]) ([k])";
        partIds = 2;
        definitions = 2;
        oneDefinition = 2;
      };
    };

    test-a-part-under-its-own-priority = {
      expr = all { part = [ (I [ (F "h" // I (mkForce [ "a" ])) ]) ]; };
      expected.part = "(a [h])";
    };

    # A guard among the definitions: the content law folds the same lists, at every level.
    test-beside-a-guard-at-every-level = {
      expr =
        let
          g = { thimble, ... }: { description = "g"; };
          sub = d: { sub = d; };
          low = d: { sub.low = d; };
          s = v: v.sub;
          l = v: v.sub.low;
        in
        {
          top = fired (v: v) [
            g
            (F "h" // I [ "a" ])
            (I (mkForce [ "b" ]))
          ];
          # a nested level is read last definition first, with or without the guard
          nested = fired s [
            g
            (sub (F "h"))
            (sub (I (mkForce [ "a" ])))
          ];
          nestedAlone = settled s [
            (sub (F "h"))
            (sub (I (mkForce [ "a" ])))
          ];
          deep = fired l [
            g
            (low (F "h" // I [ "a" ]))
            (low (I [ "b" ]))
          ];
          deepAlone = settled l [
            (low (F "h" // I [ "a" ]))
            (low (I [ "b" ]))
          ];
          guardForces = fired (v: v) [
            ({ thimble, ... }: I (mkForce [ "a" ]))
            (F "h" // I [ "b" ])
          ];
          default = fired s [
            g
            (sub (F "h"))
            (sub (I (mkDefault [ "a" ])))
          ];
          names = builtins.attrNames (
            let
              f = at [
                g
                (F "h")
              ];
            in
            f.fire ctx f.r.config.aspects.main
          );
        };
      expected = {
        top = "[h] b";
        nested = "[h] a";
        nestedAlone = "[h] a";
        deep = "a [h] b";
        deepAlone = "a [h] b";
        guardForces = "[h] a";
        default = "[h] a";
        names = [
          "description"
          "includes"
          "nixos"
        ];
      };
    };

    # A class function inside what a context function returns, beside another definition's priority. It is cured where the
    # outer function takes every coordinate the inner one reads. Where it does not, its instance gives every value of
    # that coordinate one answer (den-hoag-m4ows), so a priority still drops it, as on main: never new wrong content.
    # RED: `both` and `default` on main; `outer` on a tree that cures it before m4ows.
    test-inside-a-context-functions-result = {
      expr =
        let
          both = body: { bobbin, thimble, ... }: body;
          outer = body: { bobbin, ... }: body;
          rows = c: {
            forced = fired (v: v) [
              (c (F "h"))
              (I (mkForce [ "a" ]))
            ];
            forcedItself = fired (v: v) [
              (c (F "h" // I (mkForce [ "a" ])))
              (I [ "b" ])
            ];
            # a module function's own priority never dropped it
            byFunction = fired (v: v) [
              (c (F "h"))
              (mod (I (mkForce [ "a" ])))
            ];
            byFunctionBelow = fired (v: v.sub) [
              (c { sub = F "h"; })
              (mod { sub = I (mkForce [ "a" ]); })
            ];
            default = fired (v: v) [
              (c (F "h"))
              (I (mkDefault [ "a" ]))
            ];
            plainDefault = fired (v: v) [
              (c (P "p"))
              (I (mkDefault [ "a" ]))
            ];
          };
        in
        {
          both = rows both;
          outer = rows outer;
        };
      expected =
        let
          cured = {
            forced = "[h] a";
            forcedItself = "[h] a";
            byFunction = "[h] a";
            byFunctionBelow = "[h] a";
            default = "[h] a";
            plainDefault = "a";
          };
        in
        {
          both = cured;
          outer = cured // {
            forced = "a";
            forcedItself = "a";
          };
        };
    };

    # CONTROL, red on the first form of this repair: a definition that is switched off is not read
    test-a-switched-off-definition-is-not-read = {
      expr =
        let
          off = mod (mkIf false { nixos = throw "a missing input"; });
        in
        {
          beside =
            builtins.length
              (at [
                off
                (F "h" // I [ "a" ])
              ]).r.config.aspects.main.includes;
          besideAGuard = fired (v: v) [
            off
            ({ thimble, ... }: I [ "a" ])
          ];
        };
      expected = {
        beside = 2;
        besideAGuard = "a";
      };
    };

    # A list refuses an order that holds another property, but only in a definition that counts.
    test-an-outranked-list-is-not-judged = {
      expr = all {
        orderIf = [
          (F "h")
          (I (mkAfter (mkIf true [ "b" ])))
          (I (mkForce [ "a" ]))
        ];
        orderMerge = [
          (F "h")
          (I (mkBefore (mkMerge [ [ "b" ] ])))
          (I (mkForce [ "a" ]))
        ];
      };
      expected = {
        orderIf = "[h] a";
        orderMerge = "[h] a";
      };
    };

    # A guard below a guard is fired by whoever reads it, for that reader's own context, so nothing there answers for a
    # second one: its class functions are served, whatever they read. RED on the fourth form of this repair.
    test-a-guard-below-a-guard-serves-its-functions = {
      expr =
        let
          g = { thimble, ... }: { description = "g"; };
          c = body: { bobbin, ... }: body;
          sub =
            defs:
            let
              f = at ([ g ] ++ map (d: { sub = d; }) defs);
              s = (f.fire ctx f.r.config.aspects.main).sub;
            in
            show f (f.fire ctx s);
        in
        {
          twoDefinitions = sub [
            (c (F "h"))
            (I (mkForce [ "a" ]))
          ];
          ownForce = sub [
            (c (F "h" // I (mkForce [ "a" ])))
            { description = "t"; }
          ];
          alone = sub [ (c (F "h" // I [ "a" ])) ];
        };
      expected = {
        twoDefinitions = "[h] a";
        ownForce = "[h] a";
        alone = "[h] a";
      };
    };

    # CONTROL: the door's mark is part of the mounted table, a declared key, so a closed key set admits it.
    test-a-closed-key-set-admits-the-mark = {
      expr =
        let
          f = framework {
            cnf.closedKeys = true;
            modules = [
              { aspects.main = { bobbin, ... }: F "h" // I [ "a" ]; }
              { aspects.main.includes = [ "b" ]; }
              { aspects.main = { config, ... }: I [ "c" ]; }
            ];
          };
        in
        show f (f.fire ctx f.r.config.aspects.main);
      expected = "[h] c a b";
    };

    # CONTROL: what somebody wrote into the table by hand is refused where registrations are read, and listing an
    # aspect's `includes` reads none.
    test-an-entry-written-by-hand-is-refused-with-the-registrations = {
      expr =
        let
          f = at [
            (F "h" // I [ "a" ])
            { lambdas.mine = { }; }
          ];
        in
        {
          list = builtins.length f.r.config.aspects.main.includes;
          registrations = threw f.r.config.aspects.main.lambdas.records;
        };
      expected = {
        list = 2;
        registrations = true;
      };
    };

    # The node is declared where its function is written: what is listed beside it, or defined elsewhere, moves nothing.
    test-its-id-moves-with-no-other-edit = {
      expr =
        let
          base = idsOf [
            (F "h" // I [ "a" ])
            (P "p")
          ];
        in
        {
          one = builtins.length base;
          same = map (defs: idsOf defs == base) [
            [
              (
                F "h"
                // I [
                  "b"
                  "a"
                ]
              )
              (P "p")
            ]
            [
              (F "h")
              (P "p")
            ]
            [
              (F "h" // I (mkForce [ "a" ]))
              (P "p")
            ]
            [
              (
                F "h"
                // I [
                  "a"
                  (P "q")
                ]
              )
              (I [ "c" ])
            ]
            [
              (mod (F "h" // I [ "a" ]))
              (P "p")
            ]
          ];
        };
      expected = {
        one = 1;
        same = [
          true
          true
          true
          true
          true
        ];
      };
    };

    # CONTROL: listing `includes` reads no condition at a class key, so a condition may read the list.
    test-a-condition-may-read-the-list = {
      expr = {
        own =
          list [
            ({ config, ... }: {
              nixos = mkIf (builtins.length config.includes > 0) (fn "h");
              includes = [ "a" ];
            })
          ] == "a [h]";
        plain = list [
          {
            nixos = mkIf (throw "read") { };
            includes = [ "a" ];
          }
        ];
        # a condition over the whole result, on another key of the aspect: naming the result's keys does not ask it
        wholeResult = list [
          ({ config, ... }: mkIf (config.description != "x") (F "h" // I [ "a" ]))
          (P "p")
        ];
        nestedKey =
          builtins.length
            (at [
              ({ config, ... }: F "h" // I [ "a" ] // { sub = if config.includes == [ ] then { } else P "s"; })
            ]).r.config.aspects.main.includes;
      };
      expected = {
        own = true;
        plain = "a";
        wholeResult = "a [h]";
        nestedKey = 2;
      };
    };

    # CONTROL: what the module system refuses for a list is refused here too, and can be caught.
    test-a-list-the-module-system-refuses-is-refused = {
      expr =
        map
          (
            l:
            threw (list [
              (F "h")
              (I l)
            ])
          )
          [
            (mkForce (mkIf false [ "a" ]))
            (mkForce (mkMerge [ [ "a" ] ]))
            (mkBefore (mkForce [ "a" ]))
            "a"
            [ "a" ]
          ];
      expected = [
        true
        true
        true
        true
        false
      ];
    };

    # CONTROL: what a function returned may be given as an aspect's definition, past the loader (gen-demo c202)
    test-a-fired-result-as-a-definition = {
      expr =
        let
          f = at [ ({ thimble, ... }: { nixos = { bobbin, ... }: { marker = "h"; }; }) ];
          cnf = s1.w.cnfOf s1.w.D;
          probe =
            (genMerge.evalModuleTree { } [
              { options.aspects = (genAspects.mkAspectSchema cnf).mkAspectOption { }; }
              { aspects.probe = f.fire ctx f.r.config.aspects.main; }
            ]).config.aspects.probe;
        in
        map (x: classMarker x.nixos) probe.includes;
      expected = [ "h" ];
    };

    # A framework's aspect module writes `includes` too, past the loader. Its elements keep their places and their
    # priority, and a node whose definition lists nothing stands before them, with a guard or without.
    # RED on the first forms of this repair: the nodes stood at the end.
    test-an-aspect-modules-includes = {
      expr =
        let
          with' =
            w: defs:
            framework {
              extra = [ ({ name, ... }: { config.includes = if name == "main" then w [ "m" ] else [ ]; }) ];
              modules = [
                {
                  aspects = {
                    a = P "a";
                    b = P "b";
                    m = P "m";
                  };
                }
              ]
              ++ map (d: { aspects.main = d; }) defs;
            };
          plain =
            w: defs:
            let
              f = with' w defs;
            in
            show f f.r.config.aspects.main;
          guarded =
            w: defs:
            let
              f = with' w defs;
            in
            show f (f.fire ctx f.r.config.aspects.main);
          id = x: x;
          three = [
            (I [ "a" ])
            (F "h")
            (I [ "b" ])
          ];
        in
        {
          between = plain id three;
          after = plain mkAfter three;
          before = plain mkBefore three;
          theirForce = plain mkForce three;
          ownForce = plain id [
            (F "h")
            (I (mkForce [ "a" ]))
          ];
          ownDefault = plain mkDefault [
            (P "p")
            (I (mkDefault [ "a" ]))
          ];
          guarded = guarded id [
            ({ thimble, ... }: F "h" // I [ "a" ])
            (I [ "b" ])
          ];
          guardedForce = guarded id [
            ({ thimble, ... }: F "h")
            (I (mkForce [ "a" ]))
          ];
        };
      expected = {
        between = "[h] m a b";
        after = "[h] a b m";
        before = "[h] m a b";
        theirForce = "[h] m";
        ownForce = "[h] a";
        ownDefault = "m a";
        guarded = "[h] m a b";
        guardedForce = "[h] a";
      };
    };

    # A channel whose definitions are all switched off reads what it holds without the guard, here an aspect module's
    # count of `includes`. A class function is no element its author listed, so the count leaves it out, as it does where
    # no key is switched off (includes-as-written.nix); a fired body's too.
    test-a-switched-off-channel-counts-the-list-as-written = {
      expr =
        let
          count = countAt "main";
          countAt =
            at: defs:
            let
              f = framework {
                cnf.keySemantics = {
                  nixos.category = "class";
                  tally = {
                    category = "channel";
                    option = genMerge.mkOption {
                      type = genMerge.types.listOf genMerge.types.str;
                      default = [ ];
                    };
                  };
                };
                extra = [
                  ({ name, config, ... }: {
                    config.tally = mkIf (name == at) [ (toString (builtins.length config.includes)) ];
                  })
                ];
                modules = [ { aspects.a = P "a"; } ] ++ map (d: { aspects.main = d; }) defs;
              };
              top = f.fire ctx f.r.config.aspects.main;
              v =
                if at == "main" then
                  top
                else if isGuard top.${at} then
                  f.fire ctx top.${at}
                else
                  top.${at};
            in
            [ (toString (builtins.length v.includes)) ] ++ v.tally;
          off.tally = mkIf false [ "x" ];
        in
        {
          fired = count [
            ({ thimble, ... }: F "h" // off)
            (I (mkForce [ "a" ]))
          ];
          # written in the aspect, and in a body whose list stands
          own = count [
            (F "h" // I [ "a" ] // off)
            ({ thimble, ... }: { description = "g"; })
          ];
          inABody = count [
            ({ thimble, ... }: F "h" // I [ "a" ] // off)
            { description = "g"; }
          ];
          # and at a nested aspect, in the body and beside it
          nestedInABody = countAt "sub" [
            ({ thimble, ... }: { sub = F "h" // I [ "a" ] // off; })
            { sub.description = "p"; }
          ];
          nested = countAt "sub" [
            { sub = F "h" // I [ "a" ] // off; }
            ({ thimble, ... }: { description = "g"; })
          ];
          beside = count [
            ({ thimble, ... }: I [ "a" ])
            off
          ];
        };
      expected = {
        fired = [
          "2"
          "1"
        ];
        own = [
          "2"
          "1"
        ];
        inABody = [
          "2"
          "1"
        ];
        nestedInABody = [
          "2"
          "1"
        ];
        nested = [
          "2"
          "1"
        ];
        beside = [
          "1"
          "1"
        ];
      };
    };

    # An aspect given as another's definition brings its nodes once.
    test-lists-the-loader-did-not-write = {
      expr =
        let
          f = framework {
            modules = [
              {
                aspects = {
                  a = P "a";
                  b = P "b";
                  main = F "h" // I (mkForce [ "a" ]);
                };
              }
              ({ config, ... }: { aspects.copy = config.aspects.main; })
              { aspects.copy = I [ "b" ]; }
              ({ config, ... }: { aspects.context = { bobbin, ... }: config.aspects.main; })
              { aspects.context = I [ "b" ]; }
            ];
          };
        in
        {
          copy = show f f.r.config.aspects.copy;
          context = show f (f.fire ctx f.r.config.aspects.context);
        };
      expected = {
        copy = "a [h] b";
        context = "a [h] b";
      };
    };

    # A finished aspect given again with something written beside it passes its type as it is. A class function written
    # there stands in its list untyped, where delivery refuses it by name, as it always did. RED before: it was in no list,
    # and lost. CONTROL: `again`, with nothing written beside it.
    test-a-function-beside-a-finished-aspect-is-not-lost = {
      expr =
        let
          rows = write: {
            top = write (o: o // F "k") (c: c.copy);
            nested = write (o: { sub = o // F "k"; }) (c: c.copy.sub);
            part = write (o: o // I [ (F "k") ]) (c: c.copy);
            merged = write (o: mkMerge [ (o // F "k") ]) (c: c.copy);
            again = write (o: o // { description = "d"; }) (c: c.copy);
          };
        in
        rows (
          take: pick:
          let
            f = framework {
              modules = [
                {
                  aspects = {
                    a = P "a";
                    other = F "h" // I [ "a" ];
                  };
                }
                ({ config, ... }: { aspects.copy = take config.aspects.other; })
              ];
            };
          in
          show f (pick f.r.config.aspects)
        );
      expected = {
        top = "a [h] [k]";
        nested = "a [h] [k]";
        part = "([k])";
        merged = "a [h] [k]";
        again = "a [h]";
      };
    };

    # A condition over one part of what a module function returns is not asked by reading another part. RED when
    # `contentAt` asks it while listing the function's registrations.
    test-a-condition-over-a-returned-part-is-not-asked-by-its-sibling = {
      expr =
        let
          beside =
            part:
            mod (mkMerge [
              part
              (mkIf (throw "asked") { kid = F "k"; })
            ]);
        in
        all {
          classFunction = [ (beside (F "h")) ];
          listedFunction = [ (beside (I [ ({ thimble, ... }: P "x") ])) ];
        };
      expected = {
        classFunction = "[h]";
        listedFunction = "[x]";
      };
    };
  };
}
