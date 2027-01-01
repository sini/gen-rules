# A FUNCTION AT A CLASS KEY IS CLASSIFIED BY THE COORDINATES ITS PATTERN READS (den-hoag-6v77n; G3 and
# Q7 as amended, specs/class-key-loader-and-fired-guard-v0.md §2.1 U-R; Artemis 01MAGX587C).
#
# Its coordinates are its required formals outside `cnf.moduleArgs`, and its defaulted formals outside
# them that a DECLARED set names. With coordinates it is a closure and lifts; its condition is `has` over
# the required ones only, and a defaulted one the context lacks takes its default. With none it is a
# class module, its arguments the class's module system's: an open pattern sees module arguments only,
# never the coordinate. An undeclared defaulted formal stays the target's module argument (the `foo`
# control). Each shape is read at the loader (`static`) and in a door's output (`fired`), at a context
# holding the coordinate `bobbin` (`box`) and one without it (`bare`). RED at gen-rules c7732f0: the
# open, `_:` and defaulted shapes are refused by name, and `{ config, bobbin ? … }:` fails in the module
# system with `attribute 'bobbin' missing`.
{
  genRules,
  genAlgebra,
  genIdentity,
  genAspects,
  genProgram,
  genMerge,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (m) guardsIn isGuard;
  M = genMerge;
  attempt =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  box = {
    thimble = "x";
    bobbin = "b";
  };
  bare.thimble = "x";
  # the terminal: a class module's marker, the target supplying `pkgs` and `foo`
  mark =
    v:
    (M.evalModuleTree { } [
      {
        options.marker = M.mkOption {
          type = M.types.str;
          default = "none";
        };
      }
      {
        config._module.args = {
          pkgs = "P";
          foo = "set";
        };
      }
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
  # every class value an aspect value delivers at `ctx`: its own, then each door node fired there (a node
  # FALSE there delivers nothing), then each fired output's own
  deliver =
    f: ctx: a:
    let
      c = a.nixos or null;
      own = builtins.filter (x: x != "none") (if c == null || c == { } then [ ] else [ (mark c) ]);
      inc = flat (a.includes or [ ]);
      fired = builtins.concatMap (
        n:
        let
          o = f.fire ctx n;
        in
        if o == null then [ ] else deliver f ctx o
      ) (builtins.filter isGuard inc);
      plain = builtins.concatMap (deliver f ctx) (
        builtins.filter (x: builtins.isAttrs x && !(isGuard x)) inc
      );
    in
    own ++ fired ++ plain;
  static =
    closed: cls: ctx:
    attempt (
      let
        f = m.framework {
          modules = [ { aspects.main.nixos = cls; } ];
          inherit closed;
        };
      in
      deliver f ctx f.r.config.aspects.main
    );
  fired =
    closed: cls: ctx:
    attempt (
      let
        f = m.framework {
          modules = [ { aspects.main.includes = [ ({ thimble, ... }: { nixos = cls; }) ]; } ];
          inherit closed;
        };
      in
      deliver f ctx f.r.config.aspects.main
    );
  # shape × {static, fired} × {box, bare}, under the declared set (closed) or the open world
  cells = closed: cls: {
    static.box = static closed cls box;
    static.bare = static closed cls bare;
    fired.box = fired closed cls box;
    fired.bare = fired closed cls bare;
  };
  same = v: {
    static.box = v;
    static.bare = v;
    fired.box = v;
    fired.bare = v;
  };
  shapes = {
    open =
      args@{ ... }:
      {
        marker = if args ? bobbin then "open-box" else "open-nohost";
      };
    barearg = _: { marker = "barearg"; };
    dflt =
      {
        bobbin ? null,
        ...
      }:
      {
        marker = if bobbin == null then "dflt-nohost" else "dflt-${bobbin}";
      };
    cfgdflt =
      {
        config,
        bobbin ? null,
        ...
      }:
      {
        marker = if bobbin == null then "cfgdflt-nohost" else "cfgdflt-${bobbin}";
      };
    cdflt =
      {
        bobbin ? null,
      }:
      {
        marker = if bobbin == null then "cdflt-nohost" else "cdflt-${bobbin}";
      };
    ndflt =
      {
        bobbin ? null,
        ...
      }@a:
      {
        marker = if bobbin == null then "ndflt-nohost" else "ndflt-${bobbin}";
      };
    fdflt.__functor =
      _:
      {
        bobbin ? null,
        ...
      }:
      {
        marker = if bobbin == null then "fdflt-nohost" else "fdflt-${bobbin}";
      };
    # mixed: a required and a defaulted coordinate
    mixed =
      {
        thimble,
        bobbin ? null,
        ...
      }:
      {
        marker = "mixed-${thimble}-${if bobbin == null then "none" else bobbin}";
      };
    cfgfoo =
      {
        config,
        foo ? "dflt",
        ...
      }:
      {
        marker = "cfgfoo-${foo}";
      };
    foo =
      {
        foo ? "dflt",
        ...
      }:
      {
        marker = "foo-${foo}";
      };
    req = { bobbin, ... }: { marker = "req-${bobbin}"; };
    cfg = { config, ... }: { marker = "cfg"; };
    empty = { }: { marker = "empty"; };
  };
in
{
  flake.tests.class-key-coordinates = {
    # R1, R2: an open pattern is a class module at every arm, handed module arguments only, never the
    # coordinate the context holds.
    test-an-open-class-module-is-served-with-module-arguments-only = {
      expr = {
        D = cells true shapes.open;
        null = cells false shapes.open;
      };
      expected = {
        D = same [ "open-nohost" ];
        null = same [ "open-nohost" ];
      };
    };

    # R3: `_:` is a class module.
    test-a-bare-argument-class-module-is-served = {
      expr = {
        D = cells true shapes.barearg;
        null = cells false shapes.barearg;
      };
      expected = {
        D = same [ "barearg" ];
        null = same [ "barearg" ];
      };
    };
  }
  # R4–R7 and the gate's P-3 forms: a defaulted DECLARED coordinate lifts with `always`, read where the
  # context holds it and defaulted where it does not, at the loader and in a door's output alike.
  // builtins.listToAttrs (
    map
      (n: {
        name = "test-the-${n}-class-closure-over-a-defaulted-declared-coordinate-lifts";
        value = {
          expr = cells true shapes.${n};
          expected =
            let
              at = box: bare: {
                static = { inherit box bare; };
                fired = { inherit box bare; };
              };
            in
            if n == "mixed" then at [ "mixed-x-b" ] [ "mixed-x-none" ] else at [ "${n}-b" ] [ "${n}-nohost" ];
        };
      })
      [
        "dflt"
        "cfgdflt"
        "cdflt"
        "ndflt"
        "fdflt"
        "mixed"
      ]
  )
  // {
    # R-1 (the gate's shadow cell): under the open world (`declared = null`) a defaulted formal is the
    # target's module argument, never a coordinate, so the value the target sets is the one read.
    test-an-undeclared-defaulted-formal-reads-the-targets-module-argument = {
      expr = {
        D = cells true shapes.cfgfoo;
        null = cells false shapes.cfgfoo;
        openWorldNoConfig = cells false shapes.foo;
        declaredNoConfig = cells true shapes.foo;
      };
      expected = {
        D = same [ "cfgfoo-set" ];
        null = same [ "cfgfoo-set" ];
        openWorldNoConfig = same [ "foo-set" ];
        declaredNoConfig = same [ "foo-set" ];
      };
    };

    # Under the open world a defaulted formal names no coordinate, so `{ bobbin ? null, ... }:` is a
    # class module and its module system looks `bobbin` up (pinned by message in ../tests-error.nix).
    test-a-defaulted-formal-under-the-open-world-is-the-module-systems = {
      expr = {
        dflt = cells false shapes.dflt;
        cfgdflt = cells false shapes.cfgdflt;
      };
      expected = {
        dflt = same "refused";
        cfgdflt = same "refused";
      };
    };

    # A lifted node carries the class key its function was written at, at the loader and in a door's output,
    # through `mkIf` and `mkMerge` and inside inline content; the node of a function written in `includes`
    # carries none, though it returns the same content (den-hoag-m4ows). `fired` reads an output at a context
    # without the coordinate, so its nodes are still there to read. RED (no mark): every `lifted` list
    # holds nulls, and the two are one record to a reader. RED (every node marked): `written` holds "nixos".
    test-a-lifted-node-names-the-class-key-it-was-written-at = {
      expr =
        let
          marks = map (n: n.writtenAtClassKey or null);
          at =
            aspect:
            let
              f = m.framework {
                modules = [
                  { aspects.main = aspect; }
                  { aspects.outer.includes = [ ({ thimble, ... }: aspect) ]; }
                ];
                closed = true;
              };
              inherit (f.r.config) aspects;
            in
            {
              static = marks (guardsIn aspects.main);
              fired = marks (flatAspect (f.fire bare (builtins.head (guardsIn aspects.outer))));
            };
          flatAspect =
            a: builtins.concatMap (x: if isGuard x then [ x ] else flatAspect x) (flat (a.includes or [ ]));
          part = { bobbin, ... }: { nixos.marker = "part-${bobbin}"; };
        in
        {
          lifted = at { nixos = shapes.req; };
          underIf = at { nixos = M.mkIf true shapes.req; };
          merged = at {
            nixos = M.mkMerge [
              shapes.req
              ({ bobbin, config, ... }: { marker = "cfgreq-${bobbin}"; })
            ];
          };
          inline = at { includes = [ { nixos = shapes.req; } ]; };
          written = at { includes = [ part ]; };
          beside = at {
            nixos = shapes.req;
            includes = [ part ];
          };
        };
      expected =
        let
          both = v: {
            static = v;
            fired = v;
          };
        in
        {
          lifted = both [ "nixos" ];
          underIf = both [ "nixos" ];
          merged = both [
            "nixos"
            "nixos"
          ];
          inline = both [ "nixos" ];
          written = both [ null ];
          beside = both [
            null
            "nixos"
          ];
        };
    };

    # It says as well whether its definition writes a list: one that writes none is no list among the definitions that do.
    test-a-lifted-node-says-whether-its-definition-writes-a-list = {
      expr =
        let
          alone =
            aspect:
            map (n: n.writtenAlone or false) (
              guardsIn
                (m.framework {
                  modules = [ { aspects.main = aspect; } ];
                  closed = true;
                }).r.config.aspects.main
            );
        in
        {
          none = alone { nixos = shapes.req; };
          empty = alone {
            nixos = shapes.req;
            includes = [ ];
          };
          beside = alone {
            nixos = shapes.req;
            includes = [ ({ bobbin, ... }: { nixos.marker = "part-${bobbin}"; }) ];
          };
        };
      expected = {
        none = [ true ];
        empty = [ false ];
        beside = [
          false
          false
        ];
      };
    };

    # A node that arrives marked keeps its mark: content the loader lowered, carried by value into what a
    # function returns, is not lowered a second time.
    test-a-marked-node-carried-by-value-keeps-its-mark = {
      expr =
        let
          f = m.framework {
            modules = [
              { aspects.main.nixos = shapes.req; }
              (
                { config, ... }:
                {
                  aspects.outer.includes = [ ({ thimble, ... }: { inherit (config.aspects.main) includes; }) ];
                }
              )
            ];
            closed = true;
          };
          out = f.fire box (builtins.head (guardsIn f.r.config.aspects.outer));
        in
        map (n: n.writtenAtClassKey or null) (guardsIn out);
      expected = [ "nixos" ];
    };

    # C1 controls, unchanged from c7732f0: a module function of `cnf.moduleArgs`; a required coordinate
    # (declined where FALSE under a declared set, refused by name under the open world); `{ }:`.
    test-the-class-key-controls-are-unchanged = {
      expr = {
        cfg = cells true shapes.cfg;
        cfgNull = cells false shapes.cfg;
        req = cells true shapes.req;
        reqNull = cells false shapes.req;
        empty = cells true shapes.empty;
      };
      expected = {
        cfg = same [ "cfg" ];
        cfgNull = same [ "cfg" ];
        req = {
          static.box = [ "req-b" ];
          static.bare = [ ];
          fired.box = [ "req-b" ];
          fired.bare = [ ];
        };
        reqNull = {
          static.box = [ "req-b" ];
          static.bare = "refused";
          fired.box = [ "req-b" ];
          fired.bare = "refused";
        };
        empty = same "refused";
      };
    };
  };
}
