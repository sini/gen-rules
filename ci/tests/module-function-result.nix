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

    # Refused as the module system refuses an override on a list that is none, and where it wins: a default that
    # another definition's list beats is no more read than before. The remedy is the priority at each key.
    test-an-override-round-the-whole-configuration = {
      expr =
        let
          at = r: {
            alone = through [ (returning r) ];
            beside = through [
              plain
              (returning r)
            ];
            list = through [
              { includes = [ (marks "i") ]; }
              (returning r)
            ];
          };
          key = rank: { nixos = rank { marks = [ "B" ]; }; };
        in
        {
          force = at (mkForce B);
          default = at (mkDefault B);
          brought = at ({ imports = [ (mkForce C) ]; } // B);
          required = at ({ require = [ (mkForce C) ]; } // B);
          keyForce = at (key mkForce);
          keyDefault = at (key mkDefault);
          keyBrought = at ({ imports = [ (key mkForce) ]; } // C);
        };
      expected =
        let
          each = v: {
            alone = v;
            beside = v;
            list = v;
          };
        in
        {
          force = each "REFUSED";
          default = {
            alone = "REFUSED";
            beside = "REFUSED";
            list = [
              "B"
              "i"
            ];
          };
          brought = each "REFUSED";
          required = each "REFUSED";
          keyForce = {
            alone = [ "B" ];
            beside = [ "B" ];
            list = [
              "B"
              "i"
            ];
          };
          keyDefault = {
            alone = [ "B" ];
            beside = [ "p" ];
            list = [
              "B"
              "i"
            ];
          };
          keyBrought = {
            alone = [ "B" ];
            beside = [ "B" ];
            list = [
              "B"
              "i"
            ];
          };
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
            config.nixos = mkForce { marks = [ "B" ]; };
          };
          remedy = at {
            imports = [ C ];
            nixos = mkForce { marks = [ "B" ]; };
          };
          remedyDefault = at {
            imports = [ C ];
            nixos = mkDefault { marks = [ "B" ]; };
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

    # THE PLAIN TWIN IS THE MEASURE. A wrong content that `imports` brings beside settings is told or not as the
    # same content is in one plain set, in the same place and under each gate. Each of these is silent somewhere
    # today by gen-aspects' own law (ADR-0025, the residue of the open mode) or in an open row of it. A cure of the
    # plain form that forgets this road turns the pair apart.
    test-a-wrong-content-that-is-brought-is-told-as-its-plain-twin = {
      expr =
        let
          gates = {
            open = { };
            closed.closedKeys = true;
            recursive = {
              closedKeys = true;
              recursiveClosed = true;
            };
          };
          contents = {
            datum.foo = 3;
            list.foo = [ "W" ];
            misspeltKey.descriptionn = "W";
            misspeltModuleKey.importss = [ file ];
            nestedByUse.configg.nixos.marks = [ "W" ];
            dead.nixoss = { };
            nothing.nixoss.boot = null;
            guardAtTypo.nixoss = guardOf "W";
            inElement.includes = [ { foo = 3; } ];
            inFunctionOfList.includes = [ (returning { foo = 3; }) ];
            inGuardOfList.includes = [ (genAspects.guard always { foo = [ "W" ]; }) ];
            metaData.meta.foo = { thimble, ... }: "W";
            # controls: refused with no gate, and right under each
            orphanLeaf.nixoss.marks = [ "W" ];
            right.description = "d";
          };
          places = {
            alone = d: [ { config.aspects.main = d; } ];
            beside = d: [
              { config.aspects.main = plain; }
              { config.aspects.main = d; }
            ];
            element = d: [
              {
                config.aspects.main = plain // {
                  includes = [ d ];
                };
              }
            ];
            nested = d: [
              {
                config.aspects.main = plain // {
                  sub = d;
                };
              }
            ];
          };
          # every name of the aspect and of what it lists or nests, and its class
          all =
            v:
            if !(builtins.isAttrs v) || m.isGuard v then
              v
            else
              builtins.mapAttrs (
                k: x:
                if k == "includes" then
                  map all x
                else if k == "nixos" then
                  marksOf [ (genAspects.classModuleAt "a cell" x) ]
                else if builtins.isAttrs x then
                  all x
                else
                  x
              ) (removeAttrs v unread);
          unread = [
            "lambdas"
            "meta"
            "key"
            "id_hash"
            "name"
            "__functor"
            "_module"
          ];
          told =
            gate: modules:
            (builtins.tryEval (
              builtins.deepSeq (all (m.framework { inherit gate modules; }).r.config.aspects.main) null
            )).success;
          pair = gate: place: w: {
            brought = told gate (place (returning ({ imports = [ w ]; } // B)));
            # and the same content beside the key, in the result itself
            beside = told gate (place (returning ({ imports = [ B ]; } // w)));
            twin = told gate (place (B // w));
          };
          read = builtins.mapAttrs (
            name: gate:
            builtins.mapAttrs (_: place: builtins.mapAttrs (_: pair gate place) contents) (
              # under `recursiveClosed` any module function at a nested name is refused, a right one without this road too
              if name == "recursive" then removeAttrs places [ "nested" ] else places
            )
          ) gates;
        in
        {
          apart = lib.concatLists (
            lib.mapAttrsToList (
              gate: ps:
              lib.concatLists (
                lib.mapAttrsToList (
                  place: ws:
                  map (w: "${gate} ${place} ${w}") (
                    builtins.attrNames (lib.filterAttrs (_: x: x.brought != x.twin || x.beside != x.twin) ws)
                  )
                ) ps
              )
            ) read
          );
          controls = builtins.mapAttrs (_: ps: { inherit (ps.beside) orphanLeaf right datum; }) read;
        };
      expected =
        let
          refused = {
            brought = false;
            beside = false;
            twin = false;
          };
          served = {
            brought = true;
            beside = true;
            twin = true;
          };
        in
        {
          apart = [ ];
          controls = {
            open = {
              orphanLeaf = refused;
              right = served;
              datum = served;
            };
            closed = {
              orphanLeaf = refused;
              right = served;
              datum = refused;
            };
            recursive = {
              orphanLeaf = refused;
              right = served;
              datum = refused;
            };
          };
        };
    };

    # Where gen-merge reads no key of a module, under a condition, in an `mkMerge` or in `config`, it would be lost
    # with what it names. Whatever brings such a module, a function or a file too. The remedy is a module of its own.
    test-a-key-of-a-module-that-is-a-setting-is-refused-where-it-is-brought = {
      expr =
        let
          named = {
            imports = [ file ];
          }
          // B;
          brought = x: through [ (returning ({ imports = [ x ]; } // C)) ];
        in
        {
          condition = brought (mkIf true named);
          merged = brought (mkMerge [ ({ require = [ file ]; } // B) ]);
          config = brought { config = named; };
          function = brought (returning (mkIf true named));
          beneath = brought { imports = [ (mkIf true named) ]; };
          configUnder = brought (mkIf true { config = B; });
          off = brought (mkIf false named);
          remedy = through [
            (returning (
              {
                imports = [
                  { imports = [ file ]; }
                  (returning (mkIf true (marks "own")))
                  (mkIf true B)
                ];
              }
              // C
            ))
          ];
        };
      expected = {
        condition = "REFUSED";
        merged = "REFUSED";
        config = "REFUSED";
        function = "REFUSED";
        beneath = "REFUSED";
        configUnder = "REFUSED";
        off = [ "C" ];
        remedy = [
          "B"
          "C"
          "file"
          "own"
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
      };
    };

    # A function of the coordinates is refused beside the keys of a module, wherever it stands: a closure at a class
    # key would stand beside a definition that forces the class, and what another says in its body can't be judged
    # before it fires. Without those keys it is served as it was, and so is the remedy.
    test-a-function-of-the-coordinates-beside-the-keys-of-a-module-is-refused = {
      expr =
        let
          each = builtins.mapAttrs (
            _: r: {
              alone = through [ (returning r) ];
              guard = through [
                (guardOf "g")
                (returning r)
              ];
            }
          );
          wrong = {
            includes = [ ({ thimble, ... }: { nixoss.marks = [ "W" ]; }) ];
          };
        in
        {
          refused = each {
            imported = {
              imports = [ inList ];
            }
            // B;
            wrongBody = {
              imports = [ wrong ];
            }
            // B;
            atClass = {
              imports = [ atClass ];
            }
            // B;
            file = {
              imports = [ ./_fixtures/module-function-result/closure.nix ];
            }
            // B;
            required = {
              require = [ inList ];
            };
            returned = {
              imports = [ (returning inList) ];
            }
            // B;
            nested = {
              imports = [ { sub = inList; } ];
            }
            // B;
            inFunction = {
              imports = [ { includes = [ (returning inList) ]; } ];
            }
            // B;
            own = {
              imports = [ C ];
            }
            // B
            // inList;
            key = {
              key = "k";
            }
            // atClass;
            meta = {
              meta.x = 1;
            }
            // inList;
          };
          served = builtins.mapAttrs (_: r: through [ (returning r) ]) {
            importedAlone = {
              imports = [
                B
                inList
              ];
            };
            besideConfig = {
              imports = [ C ];
              config = atClass;
            };
          };
          remedy = through [
            (returning ({ imports = [ C ]; } // B))
            ({ thimble, ... }: marks "own-${thimble}")
          ];
        };
      expected = {
        refused = builtins.listToAttrs (
          map
            (name: {
              inherit name;
              value = {
                alone = "REFUSED";
                guard = "REFUSED";
              };
            })
            [
              "imported"
              "wrongBody"
              "atClass"
              "file"
              "required"
              "returned"
              "nested"
              "inFunction"
              "own"
              "key"
              "meta"
            ]
        );
        served = {
          importedAlone = [
            "B"
            "list-x"
          ];
          besideConfig = [
            "C"
            "class-x"
          ];
        };
        remedy = [
          "B"
          "C"
          "own-x"
        ];
      };
    };

    # The same for a module function that a closure returned: the door checks its result.
    test-the-result-of-a-function-that-a-closure-returned = {
      expr = builtins.mapAttrs (_: fired) {
        force = mkForce B;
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
        force = "REFUSED";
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
