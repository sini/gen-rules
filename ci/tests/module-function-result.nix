# What a module function returns means the same through the loader as without it. Each form stands at the
# aspect `main`, alone and beside a plain definition, and is read through the loader, by gen-merge without
# it, and by nixpkgs' module system. Contents are compared; their order is not promised.
{
  genAlgebra,
  genAspects,
  genIdentity,
  genMerge,
  genPrelude,
  lib,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (genMerge)
    mkAfter
    mkBefore
    mkDefault
    mkForce
    mkIf
    mkMerge
    mkOverride
    ;
  file = ./_fixtures/module-function-result/file.nix;
  requires = ./_fixtures/module-function-result/requires.nix;
  marks = name: { nixos.marks = [ name ]; };
  B = marks "B";
  C = marks "C";
  plain = marks "p";
  boom = throw "module-function-result: this value is not read";
  sorted = builtins.sort builtins.lessThan;
  orRefused =
    v:
    let
      t = builtins.tryEval (builtins.deepSeq v v);
    in
    if t.success then t.value else "REFUSED";

  marksOf =
    parts:
    (genMerge.evalModuleTree { } (
      [
        {
          options.marks = genMerge.mkOption {
            type = genMerge.types.listOf genMerge.types.str;
            default = [ ];
          };
        }
      ]
      ++ parts
    )).config.marks;
  frameworkOf =
    loaded: defs:
    m.framework {
      inherit loaded;
      modules = lib.imap0 (i: d: {
        key = "m${toString i}";
        config.aspects.main = d;
      }) defs;
    };
  # The class content of an aspect and of what its list holds once fired. What a node fires to is a definition, and
  # is read as one, through the type of an aspect: a class value under a condition is no module as it stands.
  served = servedAt m.ctx;
  servedAt =
    context: f:
    let
      fire =
        e:
        if m.isGuard e then
          (frameworkOf false [
            (f.fire context e)
            # a class that is off says nothing, and has to be there to be read
            { nixos = mkOverride 1499 { }; }
          ]).r.config.aspects.main
        else
          e;
      parts =
        a:
        [ (genAspects.classModuleAt "a cell" (a.nixos or { })) ]
        ++ builtins.concatMap (e: parts (fire e)) (a.includes or [ ]);
    in
    orRefused (sorted (marksOf (parts (fire f.r.config.aspects.main))));
  through = defs: served (frameworkOf true defs);
  without = defs: served (frameworkOf false defs);
  native =
    defs:
    let
      main = lib.types.submodule {
        options.nixos.marks = lib.mkOption {
          type = lib.types.listOf lib.types.str;
          default = [ ];
        };
        options.description = lib.mkOption {
          type = lib.types.str;
          default = "";
        };
      };
    in
    orRefused (
      sorted
        (lib.evalModules {
          modules = [
            { options.main = lib.mkOption { type = main; }; }
          ]
          ++ map (d: { config.main = d; }) defs;
        }).config.main.nixos.marks
    );
  returning = result: { config, ... }: result;
  readings =
    result:
    let
      at = defs: {
        through = through defs;
        without = without defs;
        nixpkgs = native defs;
      };
      f = returning result;
    in
    {
      alone = at [ f ];
      beside = at [
        plain
        f
      ];
    };
  all = v: {
    through = v;
    without = v;
    nixpkgs = v;
  };
  both = alone: beside: {
    alone = all alone;
    beside = all beside;
  };
  refused = both "REFUSED" "REFUSED";

  inherit ((genAlgebra.term genIdentity.hashIdentity).term) always;
  guardOf = name: genAspects.guard always (marks name);

  # what a closure returned, a module function among it, applied as a definition of an aspect
  fired =
    result:
    let
      f = frameworkOf true [
        { includes = [ ({ thimble, ... }: returning result) ]; }
      ];
      output = f.fire m.ctx (builtins.head (m.guardsIn f.r.config.aspects.main));
      applied = frameworkOf false [ output ];
    in
    served applied;

  # a function of a coordinate, which the loader registers
  inList = {
    includes = [ ({ thimble, ... }: marks "list-${thimble}") ];
  };
  atClass = {
    nixos =
      { thimble, ... }:
      {
        marks = [ "class-${thimble}" ];
      };
  };
  closures = result: {
    alone = through [ (returning result) ];
    beside = through [
      plain
      (returning result)
    ];
    registered = builtins.length (
      m.registered (frameworkOf true [ (returning result) ]).r.config.lambdas
    );
  };
in
{
  flake.tests.module-function-result = {
    test-require-brings-its-modules = {
      expr = {
        file = readings ({ require = [ file ]; } // B);
        nested = readings ({ require = [ requires ]; } // B);
        set = readings ({ require = [ C ]; } // B);
        function = readings ({ require = [ (returning C) ]; } // B);
        alone = readings { require = [ file ]; };
      };
      expected = {
        file = both [ "B" "file" ] [ "B" "file" "p" ];
        nested = both [ "B" "file" "nested" ] [ "B" "file" "nested" "p" ];
        set = both [ "B" "C" ] [ "B" "C" "p" ];
        function = both [ "B" "C" ] [ "B" "C" "p" ];
        alone = both [ "file" ] [ "file" "p" ];
      };
    };

    test-imports-stands-beside-settings = {
      expr = {
        file = readings ({ imports = [ file ]; } // B);
        nested = readings ({ imports = [ requires ]; } // B);
        text = readings ({ imports = [ (toString file) ]; } // B);
        function = readings ({ imports = [ (returning ({ require = [ C ]; })) ]; } // B);
        withRequire = readings (
          {
            imports = [ C ];
            require = [ file ];
          }
          // B
        );
        forced = readings ({ imports = [ (mkForce C) ]; } // B);
        besideConfig = readings {
          imports = [ file ];
          config = B;
        };
        alone = readings { imports = [ file ]; };
      };
      expected = {
        file = both [ "B" "file" ] [ "B" "file" "p" ];
        nested = both [ "B" "file" "nested" ] [ "B" "file" "nested" "p" ];
        text = both [ "B" "file" ] [ "B" "file" "p" ];
        function = both [ "B" "C" ] [ "B" "C" "p" ];
        withRequire = both [ "B" "C" "file" ] [ "B" "C" "file" "p" ];
        forced = both [ "C" ] [ "C" ];
        besideConfig = both [ "B" "file" ] [ "B" "file" "p" ];
        alone = both [ "file" ] [ "file" "p" ];
      };
    };

    test-the-other-keys-of-a-module-stand-beside-settings = {
      expr = builtins.mapAttrs (_: extra: readings (extra // B)) {
        _file._file = "here.nix";
        key.key = "k";
        _class._class = "x";
        freeformType.freeformType = null;
        disabledModules = {
          disabledModules = [ file ];
          imports = [ file ];
        };
      };
      expected = builtins.mapAttrs (_: _: both [ "B" ] [ "B" "p" ]) {
        _file = null;
        key = null;
        _class = null;
        freeformType = null;
        disabledModules = null;
      };
    };

    test-a-property-round-the-whole-configuration = {
      expr = {
        force = readings (mkForce B);
        default = readings (mkDefault B);
        override = readings (mkOverride 90 B);
        ifForce = readings (mkIf true (mkForce B));
        forceMerge = readings (
          mkForce (mkMerge [
            B
            C
          ])
        );
        mergeForce = readings (mkMerge [
          (mkForce B)
          C
        ]);
        configForce = readings { config = mkForce B; };
        # controls: right before the repair too
        ifOn = readings (mkIf true B);
        ifOff = (readings (mkIf false (marks boom))).beside;
        merge = readings (mkMerge [
          B
          C
        ]);
        none = readings B;
      };
      expected = {
        force = both [ "B" ] [ "B" ];
        default = both [ "B" ] [ "p" ];
        override = both [ "B" ] [ "B" ];
        ifForce = both [ "B" ] [ "B" ];
        forceMerge = both [ "B" "C" ] [ "B" "C" ];
        mergeForce = both [ "B" ] [ "B" ];
        configForce = both [ "B" ] [ "B" ];
        ifOn = both [ "B" ] [ "B" "p" ];
        ifOff = all [ "p" ];
        merge = both [ "B" "C" ] [ "B" "C" "p" ];
        none = both [ "B" ] [ "B" "p" ];
      };
    };

    test-what-is-no-module-is-refused = {
      expr = {
        before = readings (mkBefore B);
        after = readings (mkAfter B);
        requiredBefore = readings ({ require = [ (mkBefore C) ]; } // B);
        function = {
          alone = through [ (returning (returning B)) ];
          beside = through [
            plain
            (returning (returning B))
          ];
        };
        path = readings file;
        list = readings [ B ];
        importsNoList = builtins.mapAttrs (_: r: through [ (returning r) ]) {
          alone = {
            imports = B;
          };
          structured = {
            imports = null;
            config = B;
          };
          required = {
            require = [ { imports = B; } ];
          };
        };
        requireNull = through [ (returning ({ require = null; } // B)) ];
        requireNullBesideFunction = through [
          (returning plain)
          (returning { require = null; })
        ];
        requireBesideConfig = readings {
          require = [ file ];
          config = B;
        };
      };
      expected = {
        before = refused;
        after = refused;
        requiredBefore = refused;
        function = {
          alone = "REFUSED";
          beside = "REFUSED";
        };
        path = refused;
        list = refused;
        importsNoList = {
          alone = "REFUSED";
          structured = "REFUSED";
          required = "REFUSED";
        };
        requireNull = "REFUSED";
        requireNullBesideFunction = "REFUSED";
        requireBesideConfig = refused;
      };
    };

    # Below another property gen-merge reads the marker as settings, and B was lost with no word. The loader
    # refuses it where a key is read, as nixpkgs does; under a condition that is off no key is.
    test-an-order-below-a-property-is-refused-where-it-is-read = {
      expr =
        builtins.mapAttrs
          (_: r: {
            alone = through [ (returning r) ];
            beside = through [
              plain
              (returning r)
            ];
          })
          {
            on = mkIf true (mkBefore B);
            merged = mkMerge [
              (mkAfter B)
              C
            ];
            forced = mkForce (mkBefore B);
            config.config = mkBefore B;
            off = mkMerge [
              (mkIf false (mkBefore (marks boom)))
              C
            ];
            inner.nixos.marks = mkBefore [ "B" ];
          };
      expected = {
        on = {
          alone = "REFUSED";
          beside = "REFUSED";
        };
        merged = {
          alone = "REFUSED";
          beside = "REFUSED";
        };
        forced = {
          alone = "REFUSED";
          beside = "REFUSED";
        };
        config = {
          alone = "REFUSED";
          beside = "REFUSED";
        };
        off = {
          alone = [ "C" ];
          beside = [
            "C"
            "p"
          ];
        };
        inner = {
          alone = [ "B" ];
          beside = [
            "B"
            "p"
          ];
        };
      };
    };

    # An order stands round no list there either, and the guard was lost with no word. Under a condition that is
    # off it is no more read than before.
    test-an-order-round-a-guard-or-no-set-is-refused = {
      expr =
        builtins.mapAttrs
          (
            _: v:
            through [
              plain
              (returning v)
            ]
          )
          {
            guard = mkBefore (guardOf "g");
            ifGuard = mkIf true (mkAfter (guardOf "g"));
            offGuard = mkIf false (mkBefore (guardOf "g"));
            closure = mkBefore ({ thimble, ... }: B);
            nothing = mkBefore null;
            list = mkBefore [ B ];
            offUnread = mkMerge [
              (mkIf false (mkBefore boom))
              C
            ];
          };
      expected = {
        guard = "REFUSED";
        ifGuard = "REFUSED";
        offGuard = [ "p" ];
        closure = "REFUSED";
        nothing = "REFUSED";
        list = "REFUSED";
        offUnread = [
          "C"
          "p"
        ];
      };
    };

    # The names of a module are no settings, so an override round them would lose what they bring. The remedy that
    # the refusal names serves both.
    test-an-override-round-a-set-with-imports-is-refused-and-its-remedy-serves = {
      expr =
        let
          at = r: {
            alone = through [ (returning r) ];
            beside = through [
              plain
              (returning r)
            ];
            guard = through [
              (guardOf "g")
              (returning r)
            ];
          };
        in
        {
          imports = at (mkForce ({ imports = [ file ]; } // B));
          require = at (mkDefault ({ require = [ C ]; } // B));
          # no class key in it: the file was lost with no word
          alone = at (mkForce {
            imports = [ file ];
          });
          config = at (mkForce {
            config = C;
          });
          options = at (mkForce (B // { options.extra = genMerge.mkOption { }; }));
          remedyOptions = at {
            options.extra = genMerge.mkOption { default = null; };
            config = mkForce B;
          };
          remedy = at {
            imports = [ C ];
            config = mkForce B;
          };
          remedyDefault = at {
            imports = [ C ];
            config = mkDefault B;
          };
        };
      expected =
        let
          each = v: {
            alone = v;
            beside = v;
            guard = v;
          };
        in
        {
          imports = each "REFUSED";
          require = each "REFUSED";
          alone = each "REFUSED";
          config = each "REFUSED";
          options = each "REFUSED";
          remedyOptions = each [ "B" ];
          remedy = each [ "B" ];
          remedyDefault = {
            alone = [ "C" ];
            beside = [
              "C"
              "p"
            ];
            guard = [
              "C"
              "g"
            ];
          };
        };
    };

    # OPEN, and named here as it is today: a closure under a default is ranked among the lists, so a list of another
    # definition takes it with no word; right would be the closure and the list. A forced configuration of another
    # class beside it is served, as the same priority written at the key is, and so gives no sign of it.
    test-a-closure-lost-to-a-list-beside-an-overridden-configuration = {
      expr =
        let
          beside =
            first:
            served (
              m.framework {
                classes.home.category = "class";
                modules = map (d: { config.aspects.main = d; }) [
                  first
                  (returning (mkDefault atClass))
                  { includes = [ (marks "i") ]; }
                ];
              }
            );
          home.marks = [ "h" ];
        in
        {
          whole = beside (
            returning (mkForce {
              inherit home;
            })
          );
          byHand = beside { home = mkForce home; };
        };
      expected = {
        whole = [ "i" ];
        byHand = [ "i" ];
      };
    };

    # OPEN, and named here as it is today: the body of a context function that a module function lists is not judged
    # beside a guard, by whatever road it came. Written plain beside the guard it is refused where it is delivered.
    test-a-wrong-body-of-a-listed-function-beside-a-guard-is-silent = {
      expr =
        let
          beside =
            r:
            through [
              (guardOf "g")
              (returning r)
            ];
          wrong = {
            class = {
              includes = [ ({ thimble, ... }: { nixoss.marks = [ "W" ]; }) ];
            };
            leaf = {
              includes = [ ({ thimble, ... }: { marks = [ "W" ]; }) ];
            };
          };
        in
        builtins.mapAttrs (_: w: {
          result = beside (B // w);
          imports = beside ({ imports = [ w ]; } // B);
          importedFunction = beside ({ imports = [ (returning w) ]; } // B);
          require = beside ({ require = [ w ]; } // B);
        }) wrong;
      expected =
        let
          silent = [
            "B"
            "g"
          ];
          each = {
            result = silent;
            imports = silent;
            importedFunction = silent;
            require = silent;
          };
        in
        {
          class = each;
          leaf = each;
        };
    };

    # An override takes its rank to settings alone: a list of another definition stands, and one in the same
    # configuration is ranked with it.
    test-an-override-reaches-no-list-that-was-not-written = {
      expr =
        let
          list = {
            includes = [ (marks "i") ];
          };
          at = ds: r: {
            through = through (ds ++ [ (returning r) ]);
            without = without (ds ++ [ (returning r) ]);
          };
        in
        {
          force = at [ list ] (mkForce B);
          default = at [ list ] (mkDefault B);
          forceListed = at [ list ] (mkForce (B // { includes = [ C ]; }));
          function = through [ (returning { imports = [ (returning (mkForce B)) ]; }) ];
        };
      expected =
        let
          same = v: {
            through = v;
            without = v;
          };
        in
        {
          force = same [
            "B"
            "i"
          ];
          default = same [
            "B"
            "i"
          ];
          forceListed = same [
            "B"
            "C"
          ];
          function = [ "B" ];
        };
    };

    # A path is refused beside a guard as alone, so no closure in the file passes the loader by; the remedy
    # that the refusal names serves the file, its closures under their own conditions.
    test-a-path-beside-a-guard-is-refused-and-its-remedy-serves = {
      expr =
        let
          bound = ./_fixtures/module-function-result/bound.nix;
          beside =
            context: r:
            servedAt context (
              frameworkOf true [
                (guardOf "g")
                (returning r)
              ]
            );
          less.thimble = "x";
        in
        {
          path = beside m.ctx file;
          closure = beside less bound;
          remedy = beside m.ctx { imports = [ file ]; };
          remedyBound = beside m.ctx { imports = [ bound ]; };
        };
      expected = {
        path = "REFUSED";
        closure = "REFUSED";
        remedy = [
          "file"
          "g"
        ];
        remedyBound = [
          "bound-b"
          "g"
        ];
      };
    };

    # A file is known by the key that it names, as in the module system: the first of one key stands.
    test-a-file-is-known-by-its-own-key =
      let
        again = {
          key = "K";
        }
        // marks "again";
        keyed = ./_fixtures/module-function-result/keyed.nix;
        keyedFunction = ./_fixtures/module-function-result/keyed-function.nix;
      in
      {
        expr = {
          set = readings {
            imports = [
              keyed
              again
            ];
          };
          function = readings {
            imports = [
              keyedFunction
              again
            ];
          };
          second = readings {
            imports = [
              again
              keyed
            ];
          };
          twice = readings {
            imports = [
              file
              file
            ];
          };
        };
        expected = {
          set = both [ "keyed" ] [ "keyed" "p" ];
          function = both [ "keyed-function" ] [ "keyed-function" "p" ];
          second = both [ "again" ] [ "again" "p" ];
          twice = both [ "file" ] [ "file" "p" ];
        };
      };

    test-what-is-not-read-stays-unread = {
      expr =
        let
          other = defs: (frameworkOf true defs).r.config.aspects.main.description;
          text = {
            description = "d";
          };
        in
        {
          requireContent = other [ (returning ({ require = [ { nixos = boom; } ]; } // text)) ];
          importOff = through [ (returning ({ imports = [ (mkIf false (marks boom)) ]; } // B)) ];
          forcedClass = other [ (returning (mkForce ({ nixos = boom; } // text))) ];
          defaultClass = other [ (returning (mkDefault ({ nixos = boom; } // text))) ];
          argument = through [
            (
              {
                config,
                unasked ? boom,
                ...
              }:
              { require = [ C ]; } // B
            )
          ];
          # the shape of the class value waits on the aspect's own configuration
          ownConfig = through [
            (
              { config, ... }:
              mkDefault {
                description = "d";
                nixos = if config.description == "d" then { marks = [ "own" ]; } else boom;
              }
            )
          ];
        };
      expected = {
        requireContent = "d";
        importOff = [ "B" ];
        forcedClass = "d";
        defaultClass = "d";
        argument = [
          "B"
          "C"
        ];
        ownConfig = [ "own" ];
      };
    };

    test-a-closure-in-what-is-brought-is-registered = {
      expr = {
        required = closures ({ require = [ inList ]; } // B);
        imported = closures ({ imports = [ atClass ]; } // B);
        file = closures ({ require = [ ./_fixtures/module-function-result/closure.nix ]; } // B);
        function = closures ({ require = [ (returning ({ imports = [ inList ]; } // B)) ]; } // atClass);
      };
      expected = {
        required = {
          alone = [
            "B"
            "list-x"
          ];
          beside = [
            "B"
            "list-x"
            "p"
          ];
          registered = 1;
        };
        imported = {
          alone = [
            "B"
            "class-x"
          ];
          beside = [
            "B"
            "class-x"
            "p"
          ];
          registered = 1;
        };
        file = {
          alone = [
            "B"
            "file-x"
          ];
          beside = [
            "B"
            "file-x"
            "p"
          ];
          registered = 1;
        };
        function = {
          alone = [
            "B"
            "class-x"
            "list-x"
          ];
          beside = [
            "B"
            "class-x"
            "list-x"
            "p"
          ];
          registered = 2;
        };
      };
    };

    # The same for a module function that a closure returned: the door checks its result.
    test-the-result-of-a-function-that-a-closure-returned = {
      expr = builtins.mapAttrs (_: fired) {
        force = mkForce B;
        ifForce = mkIf true (mkForce B);
        require = {
          require = [ file ];
        }
        // B;
        imports = {
          imports = [ file ];
        }
        // B;
        orderBelow = mkIf true (mkBefore B);
        none = B;
      };
      expected = {
        force = [ "B" ];
        ifForce = [ "B" ];
        require = [
          "B"
          "file"
        ];
        imports = [
          "B"
          "file"
        ];
        orderBelow = "REFUSED";
        none = [ "B" ];
      };
    };

  };
}
