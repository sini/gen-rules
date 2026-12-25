# A CLASS FUNCTION TAKEN FROM ANOTHER ASPECT WITH ITS SLOT. `inherit (other) nixos includes` brings the function's node in
# the copied list and its slot in the class value. It is content of the class key, so a priority on `includes` that drops
# the copied list does not drop the function, as it does not drop one written in the aspect (lifted-place.nix). It then stands
# after every element: nixpkgs reads what a finished aspect brings one import deeper.
#
# `a`, `b` are listed by name, `[h]` is the node of the class function marked `h`. `other` holds `[h]` and lists `b`.
# nixpkgs delivers `h` and `a` in every row of the first two cells (the function a plain module, a guard its body).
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
    mkDefault
    mkForce
    mkIf
    mkMerge
    ;
  fn = marker: { thimble, ... }: { inherit marker; };
  other = {
    nixos = fn "h";
    includes = [ "b" ];
  };
  I = includes: { inherit includes; };
  force = I (mkForce [ "a" ]);
  forceF = { config, ... }: I (mkForce [ "a" ]);
  # `main`'s definitions: attrsets, module functions, or `{ from = aspects: definition; }`
  at =
    defs:
    framework {
      modules = [
        {
          aspects = {
            a.nixos.marker = "a";
            b.nixos.marker = "b";
            inherit other;
            third.nixos = fn "q";
          };
        }
      ]
      ++ map (
        d:
        if d ? from then
          ({ config, ... }: { aspects.main = d.from config.aspects; })
        else
          { aspects.main = d; }
      ) defs;
    };
  name =
    f: x:
    if builtins.isString x then
      x
    else if isGuard x then
      "[${classMarker (f.fire ctx x).nixos}]"
    else
      "?";
  read =
    fired: defs:
    let
      f = at defs;
      v = f.r.config.aspects.main;
    in
    builtins.concatStringsSep " " (map (name f) (if fired then f.fire ctx v else v).includes);
  plain = builtins.mapAttrs (_: read false);
  guarded = builtins.mapAttrs (_: read true);
  g = { thimble, ... }: { description = "g"; };
  below = {
    sub = { thimble, ... }: { description = "g"; };
  };
  both.from = c: { inherit (c.other) nixos includes; };
  whole.from = c: c.other;
  slash.from = c: c.other // { };
in
{
  flake.tests.copied-class-function = {
    # RED before: `a` in the first four, silently
    test-a-priority-on-includes-does-not-drop-it = {
      expr = plain {
        written = [
          both
          force
        ];
        moduleFunction = [
          both
          forceF
        ];
        copyByDefault = [
          {
            from = c: {
              inherit (c.other) nixos;
              includes = mkDefault c.other.includes;
            };
          }
          (I [ "a" ])
        ];
        oneDefinition = [
          {
            from =
              c:
              mkMerge [
                (both.from c)
                force
              ];
          }
        ];
        classUnderProperty = [
          {
            from = c: {
              nixos = mkIf true c.other.nixos;
              inherit (c.other) includes;
            };
          }
          force
        ];
        # CONTROL: `mkDefault` beside a list that stands drops the default
        default = [
          both
          ({ config, ... }: I (mkDefault [ "a" ]))
        ];
      };
      expected = {
        written = "a [h]";
        moduleFunction = "a [h]";
        copyByDefault = "a [h]";
        oneDefinition = "a [h]";
        classUnderProperty = "a [h]";
        default = "b [h]";
      };
    };

    # RED before: `a` in all, silently
    test-nor-beside-a-guard = {
      expr = guarded {
        written = [
          both
          force
          g
        ];
        moduleFunction = [
          both
          forceF
          g
        ];
        below = [
          both
          forceF
          below
          g
        ];
        whole = [
          whole
          forceF
          g
        ];
        wholeWritten = [
          whole
          force
          g
        ];
        slash = [
          slash
          forceF
          g
        ];
        inBody = [
          { from = c: { thimble, ... }: { inherit (c.other) nixos includes; }; }
          force
        ];
      };
      expected = {
        written = "a [h]";
        moduleFunction = "a [h]";
        below = "a [h]";
        whole = "a [h]";
        wholeWritten = "a [h]";
        slash = "a [h]";
        inBody = "a [h]";
      };
    };

    # What goes with the list: a function whose slot the definition did not copy, or copied under a condition that fails.
    # A list that stands, or that holds the function itself, brings it once; two copies bring two.
    test-only-with-its-slot-and-as-often-as-copied = {
      expr = plain {
        listAlone = [
          { from = c: { inherit (c.other) includes; }; }
          force
        ];
        ownContent = [
          {
            from = c: {
              inherit (c.other) includes;
              nixos.marker = "p";
            };
          }
          force
        ];
        off = [
          { from = c: mkIf false { inherit (c.other) nixos includes; }; }
          force
        ];
        # the class value holds one of the two functions the list holds
        oneOfTwo = [
          {
            from = c: {
              inherit (c.other) nixos;
              includes = c.other.includes ++ c.third.includes;
            };
          }
          force
        ];
        wholeAlone = [ whole ];
        slashAlone = [ { from = c: c.other // { description = "s"; }; } ];
        kept = [
          {
            from = c: {
              inherit (c.other) nixos;
              includes = mkForce (c.other.includes ++ [ "a" ]);
            };
          }
        ];
        keptElsewhere = [
          both
          { from = c: { includes = mkForce c.other.includes; }; }
        ];
        twice = [
          both
          both
          force
        ];
        ownBeside = [
          both
          { nixos = fn "k"; }
          force
        ];
      };
      expected = {
        listAlone = "a";
        ownContent = "a";
        off = "a";
        oneOfTwo = "a [h]";
        wholeAlone = "b [h]";
        slashAlone = "b [h]";
        kept = "b [h] a";
        keptElsewhere = "b [h]";
        twice = "a [h] [h]";
        ownBeside = "[k] a [h]";
      };
    };
    # two copies of one function are two nodes: with one address, one of them is not delivered
    test-each-copy-is-a-node = {
      expr = builtins.length (
        builtins.attrNames (
          builtins.listToAttrs (
            map
              (n: {
                name = builtins.toJSON n.meta.loc;
                value = null;
              })
              (
                builtins.filter isGuard
                  (at [
                    both
                    both
                    force
                  ]).r.config.aspects.main.includes
              )
          )
        )
      );
      expected = 2;
    };
    # RED before: 1. The same function twice in ONE definition is two nodes too
    test-twice-in-one-definition = {
      expr = builtins.length (
        builtins.attrNames (
          builtins.listToAttrs (
            map
              (n: {
                name = builtins.toJSON n.meta.loc;
                value = null;
              })
              (
                builtins.filter isGuard
                  (at [
                    {
                      from = c: {
                        nixos = mkMerge [
                          c.other.nixos
                          c.other.nixos
                        ];
                        includes = c.other.includes ++ c.other.includes;
                      };
                    }
                    force
                  ]).r.config.aspects.main.includes
              )
          )
        )
      );
      expected = 2;
    };
    # `outranked`: a priority dropped the list the function stood in, and it stays in that aspect's finished `includes` for
    # its slot. Copied into a context function's result without the slot it is nothing. With the slot it stands there, not
    # at the position it was taken from. RED before: `[h] a` in the first three, and the reader refused.
    test-an-outranked-function-in-a-functions-result =
      let
        copied = c: { inherit (c.outranked) includes; };
        outranked = [
          both.from
          (_: force)
        ];
        own = [
          (_: { nixos = fn "h"; })
          (_: force)
        ];
        result =
          definitions: body:
          let
            f = framework {
              modules = [
                {
                  aspects = {
                    a.nixos.marker = "a";
                    b.nixos.marker = "b";
                    inherit other;
                  };
                }
                ({ config, ... }: { aspects.main = { thimble, ... }: body config.aspects; })
              ]
              ++ map (d: { config, ... }: { aspects.outranked = d config.aspects; }) definitions;
            };
          in
          {
            inherit f;
            v = f.fire ctx f.r.config.aspects.main;
          };
        names = r: builtins.concatStringsSep " " (map (name r.f) r.v.includes);
        withSlot = result outranked (c: {
          inherit (c.outranked) nixos includes;
        });
      in
      {
        expr = {
          list = names (result outranked copied);
          own = names (result own copied);
          inPart = names (
            let
              r = result outranked (c: {
                includes = [ (copied c) ];
              });
            in
            r // { v = builtins.head r.v.includes; }
          );
          withSlot = names withSlot;
          placed = map (x: x.meta ? loc) (builtins.filter isGuard withSlot.v.includes);
          # CONTROL: one that stood in the list is an element like any other
          standing = names (result [ both.from ] copied);
        };
        expected = {
          list = "a";
          own = "a";
          inPart = "a";
          withSlot = "a [h]";
          placed = [ false ];
          standing = "b [h]";
        };
      };
    # An aspect module that counts `config.includes` counts the list the author's priority left, also where the reading
    # goes through a fired body. nixpkgs: 1.
    test-a-module-counts-no-dropped-list = {
      expr =
        let
          f = framework {
            cnf.keySemantics = {
              nixos.category = "class";
              count = {
                category = "channel";
                option = genMerge.mkOption {
                  type = genMerge.types.listOf genMerge.types.str;
                  default = [ ];
                };
              };
            };
            extra = [
              ({ config, ... }: { count = mkDefault [ (toString (builtins.length config.includes)) ]; })
            ];
            modules = [
              {
                aspects = {
                  a.nixos.marker = "a";
                  b.nixos.marker = "b";
                  inherit other;
                  main = force;
                };
              }
              (
                { config, ... }:
                {
                  aspects.main =
                    { thimble, ... }:
                    {
                      inherit (config.aspects.other) nixos includes;
                      count = mkIf false [ "q" ];
                    };
                }
              )
            ];
          };
        in
        (f.fire ctx f.r.config.aspects.main).count;
      expected = [ "1" ];
    };
    # The same in a guard term's body, which passes no loader, beside another definition: at its own list and in the parts
    # written in it. RED before: `[h] a` in the first three, and the reader refused.
    test-an-outranked-function-in-a-terms-body =
      let
        T = genAspects.guard (genAspects.pred.has "thimble");
        fired =
          body: more:
          let
            f = framework {
              modules = [
                {
                  aspects = {
                    a.nixos.marker = "a";
                    b.nixos.marker = "b";
                    outranked = {
                      nixos = fn "h";
                    };
                    main = more;
                  };
                }
                { aspects.outranked = force; }
                ({ config, ... }: { aspects.main = T (body config.aspects.outranked); })
              ];
            };
            show =
              l:
              map (
                x:
                if builtins.isAttrs x && !(isGuard x) then
                  "(${builtins.concatStringsSep " " (show x.includes)})"
                else
                  name f x
              ) l;
          in
          builtins.concatStringsSep " " (show (f.fire ctx f.r.config.aspects.main).includes);
        beside = I [ "b" ];
      in
      {
        expr = {
          list = fired (o: { inherit (o) includes; }) beside;
          part = fired (o: { includes = [ { inherit (o) includes; } ]; }) beside;
          partInPart = fired (o: { includes = [ { includes = [ { inherit (o) includes; } ]; } ]; }) beside;
          # CONTROL: with its slot it stands, and the class is refused at delivery
          withSlot = fired (o: { inherit (o) nixos includes; }) beside;
        };
        expected = {
          list = "b a";
          part = "b (a)";
          partInPart = "b ((a))";
          withSlot = "b [h] a";
        };
      };
    # PINNED, today's behaviour, not the wished one. A function whose list a priority dropped stays in the finished
    # `includes`, so a reader of that list sees one element more than nixpkgs has (there: `a`). A copy of both keys takes
    # the function from there, as nixpkgs delivers it. Hidden from the reader, it would be lost in the copy.
    test-a-reader-sees-the-function-a-copy-needs = {
      expr =
        let
          f = framework {
            modules = [
              {
                aspects = {
                  a.nixos.marker = "a";
                  b.nixos.marker = "b";
                  inherit other;
                  mid = force;
                };
              }
              (
                { config, ... }:
                {
                  aspects.mid = both.from config.aspects;
                  aspects.main = { inherit (config.aspects.mid) nixos includes; };
                }
              )
            ];
          };
          list = n: builtins.concatStringsSep " " (map (name f) f.r.config.aspects.${n}.includes);
        in
        {
          read = list "mid";
          copy = list "main";
        };
      expected = {
        read = "a [h]";
        copy = "a [h]";
      };
    };
  };
}
