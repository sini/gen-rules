# A derivation refers to itself (`out`, `all`), so the loader's search for functions stops at one. The
# search cells read `walk.aspectAt` itself; the last two go through the loader and the door. Without the
# boundary each search below ends in a stack overflow, which no cell can catch.
{
  genAlgebra,
  genIdentity,
  genAspects,
  genMerge,
  genPrelude,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  walk = import ../../lib/walk.nix {
    T = genAlgebra.term genIdentity.hashIdentity;
    aspects = genAspects;
    merge = genMerge;
    prelude = genPrelude;
  };
  mode = {
    cnf = {
      keySemantics.nixos.category = "class";
      inherit (m.w) moduleArgs;
    };
    declared = null;
    idOf = pos: _: builtins.toJSON pos;
    node = condition: ref: _: {
      inherit condition ref;
    };
  };
  load = (walk.walk mode).aspectAt [ "a" ];
  door = (walk.walk (mode // { strict = true; })).aspectAt [ ];
  found = v: map (x: x.pos) (load v).found;

  # shaped as `derivation` makes one: it holds itself twice over
  drv =
    let
      d = {
        type = "derivation";
        outPath = "/x";
        drvPath = "/y";
        out = d;
        all = [ d ];
      };
    in
    d;
  inner = { thimble, ... }: { description = "c"; };

  # a set that says in every way that it is a derivation, written by hand
  forged = {
    type = "derivation";
    outPath = "/x";
    drvPath = "/y";
    also = "kept";
    f = n: n + 1;
    sub.g = n: n * 2;
  };
  fired =
    body:
    let
      f = m.framework {
        modules = [
          {
            key = "d";
            config.aspects.main.includes = [ ({ thimble, ... }: body) ];
          }
        ];
      };
    in
    f.fire m.ctx (builtins.head (m.guardsIn f.r.config.aspects.main));
in
{
  flake.tests.derivation = {
    test-no-search-enters-a-derivation = {
      expr = map found [
        drv
        { buildTool = drv; }
        { sub.buildTool = drv; }
        { includes = [ drv ]; }
        { includes = [ { buildTool = drv; } ]; }
        { buildTool = genMerge.mkIf true drv; }
        { buildTool = genMerge.mkMerge [ drv ]; }
        { buildTool = genMerge.mkForce drv; }
        { buildTool = genMerge.mkBefore drv; }
      ];
      expected = builtins.genList (_: [ ]) 9;
    };

    test-a-closure-beside-a-derivation-is-still-found = {
      expr = found {
        buildTool = drv;
        includes = [
          drv
          inner
        ];
        zTool = drv;
      };
      expected = [
        [
          "a"
          "includes"
          1
        ]
      ];
    };

    test-the-derivation-is-handed-on = {
      expr = (load { buildTool = drv; }).value.buildTool.outPath == drv.outPath;
      expected = true;
    };

    # `outPath` and `drvPath` are asked by name. A set with fewer of the three is searched as any set is,
    # a function in it found.
    test-a-set-that-only-looks-like-a-derivation-is-searched = {
      expr =
        map
          (
            s:
            builtins.length (found {
              buildTool = s // {
                inherit inner;
              };
            })
          )
          [
            { type = "derivation"; }
            {
              type = "derivation";
              outPath = "/x";
            }
            {
              type = "derivation";
              drvPath = "/y";
            }
            {
              outPath = "/x";
              drvPath = "/y";
              type = "other";
            }
          ];
      expected = [
        1
        1
        1
        1
      ];
    };

    # only a search compares `type`: the value's reader reads what it read before
    test-a-value-is-read-without-its-type = {
      expr =
        builtins.attrNames
          (load {
            outPath = throw "OUT-READ";
            drvPath = throw "DRV-READ";
            type = throw "TYPE-READ";
            nixos = { };
          }).value;
      expected = [
        "drvPath"
        "includes"
        "nixos"
        "outPath"
        "type"
      ];
    };

    test-the-door-marks-a-derivation-at-an-aspect-position = {
      expr = map (v: map (b: b.pos) (door v).bad) [
        drv
        { buildTool = drv; }
        { sub.buildTool = drv; }
        { includes = [ drv ]; }
        {
          meta.pkg = drv;
          description = "d";
        }
        { nixos.package = drv; }
      ];
      expected = [
        [ [ ] ]
        [ [ "buildTool" ] ]
        [
          [
            "sub"
            "buildTool"
          ]
        ]
        [
          [
            "includes"
            0
          ]
        ]
        [ ]
        [ ]
      ];
    };

    # the remedies of the door's refusal, on the aspect that meets it: one of the three names gone, or the
    # package in class content or `meta`
    test-the-remedies-for-a-set-taken-for-a-package-serve-the-closure = {
      expr =
        map
          (
            main:
            let
              f = m.framework {
                modules = [
                  {
                    config.aspects.main = main // {
                      includes = [ m.inner ];
                    };
                  }
                ];
              };
            in
            map (n: (f.fire m.ctx n).description) (m.guardsIn f.r.config.aspects.main)
          )
          [
            {
              type = "derivation";
              outPath = "/x";
              drvPathOfIt = "/y";
            }
            { nixos.package = drv; }
            { meta.package = drv; }
          ];
      expected = [
        [ "T-x" ]
        [ "T-x" ]
        [ "T-x" ]
      ];
    };

    # a derivation, and a set written by hand as one, reach the reader of a data key whole: every name,
    # and each function still callable
    test-a-data-key-carries-the-set-whole = {
      expr =
        let
          o = fired {
            meta.pkg = drv;
            meta.fake = forged;
          };
        in
        {
          pkg = o.meta.pkg.outPath == drv.outPath;
          names = builtins.attrNames o.meta.fake;
          f = o.meta.fake.f 41;
          g = o.meta.fake.sub.g 21;
          inherit (o.meta.fake) also type;
        };
      expected = {
        pkg = true;
        names = [
          "also"
          "drvPath"
          "f"
          "outPath"
          "sub"
          "type"
        ];
        f = 42;
        g = 42;
        also = "kept";
        type = "derivation";
      };
    };
  };
}
