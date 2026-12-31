# A CLOSURE WRITTEN `{ ... }:` reads nothing. Its identifier says so, the door hands it nothing, and every
# scope that lists such an aspect shares one instance. A function inside it is written for each scope that
# reaches it, so every tree here stands under three scopes: with one alone, a value taken from the wrong
# scope cannot be seen.
{
  genRules,
  genAlgebra,
  genIdentity,
  genAspects,
  genMerge,
  genPrelude,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  scopes = import ./_fixtures/scopes.nix args;
  inherit (scopes)
    mark
    inner
    thimbles
    treeOf
    treeWith
    ;
  world = import ./_fixtures/world.nix args;
  terminal = import ./_fixtures/terminal.nix args;
  walk = import ../../lib/walk.nix {
    T = genAlgebra.term genIdentity.hashIdentity;
    aspects = genAspects;
    merge = genMerge;
    prelude = genPrelude;
  };
  reads = f: (walk.patternOf f).reads;

  whole = a: treeOf (_: [ "a" ]) { inherit a; };
  tree = a: { inherit (whole a) instances served; };
  each = f: genPrelude.genAttrs thimbles (n: [ (f n) ]);

  # A rule body with a callback at a declared slot, fired where `extra` names are supplied beside the
  # thimble: the callback's identifier, and what the callback answers.
  ruleAt =
    rule: extra:
    let
      c = terminal.mk {
        planned = false;
        rules.p = rule;
      };
      row = {
        context = {
          thimble = "x";
        }
        // extra;
        sources = {
          thimble = m.src "x";
        }
        // builtins.mapAttrs (n: _: m.src n) extra;
      };
      fired = builtins.head (c.fireRow row);
      id = fired.target.instantiate.id;
    in
    {
      inherit id;
      answer =
        (c.door (
          row
          // {
            inherit id;
            args.modules = [ ];
          }
        )).right.output;
    };
  callback = says: [
    (terminal.realize {
      name = "p";
      instantiate = { modules }: says;
    })
  ];
  # whether the callback keeps its identifier when the place supplies a new name, and its answer there
  underANewName =
    rule:
    let
      before = ruleAt rule { };
      after = ruleAt rule { bobbin = "b"; };
    in
    {
      sameId = before.id == after.id;
      inherit (after) answer;
    };
in
{
  flake.tests.empty-header = {
    # What the identifier holds. RED for `open` and `functorOpen` while an open pattern alone decides; RED
    # for `functorSilent` while the published arguments are believed.
    test-the-identifier-says-what-a-header-reads = {
      expr = builtins.mapAttrs (_: reads) {
        open = { ... }: 1;
        whole = args: 1;
        wholeNamed = args@{ ... }: 1;
        wholeNamedBehind = { ... }@args: 1;
        empty = { }: 1;
        one = { a, ... }: 1;
        functorWhole = {
          __functor = _: args: 1;
        };
        functorOpen = {
          __functor = _: { ... }: 1;
        };
        functorSilent = {
          __functor =
            _:
            {
              thimble ? null,
              ...
            }:
            1;
          __functionArgs = { };
        };
      };
      expected = {
        open = [ ];
        whole = null;
        wholeNamed = null;
        wholeNamedBehind = null;
        empty = [ ];
        one = [ "a" ];
        functorWhole = null;
        functorOpen = [ ];
        functorSilent = null;
      };
    };

    # One instance for all three.
    test-one-instance-serves-every-scope = {
      expr = tree ({ ... }: mark "a");
      expected = {
        instances = 1;
        served = each (_: "a");
      };
    };

    # A function inside the shared one: one shared, and one for each scope. RED while the door counts what
    # the first scope supplies as received: `source-rebound` at the second.
    test-a-function-inside-is-each-scopes-own = {
      expr = builtins.mapAttrs (_: tree) {
        formals = { ... }: { includes = [ inner ]; };
        whole = { ... }: { includes = [ (args: mark "in-${args.thimble}") ]; };
        classKey = { ... }: { nixos = { thimble, ... }: { marks = [ "in-${thimble}" ]; }; };
        nested = { ... }: { includes = [ ({ ... }: { includes = [ inner ]; }) ]; };
      };
      expected =
        genPrelude.genAttrs
          [
            "formals"
            "whole"
            "classKey"
            "nested"
          ]
          (_: {
            instances = 4;
            served = each (n: "in-${n}");
          });
    };

    # Inside a function that takes the thimble, the `{ ... }:` belongs to that function's instance and
    # adds none of its own.
    test-inside-a-function-that-takes-a-name = {
      expr = tree ({ thimble, ... }: { includes = [ ({ ... }: { includes = [ inner ]; }) ]; });
      expected = {
        instances = 3;
        served = each (n: "in-${n}");
      };
    };

    # A function at a key that is no class is one field of the shared entry, under `{ ... }:` as under `{ }:`,
    # so scopes that supply its name from different sources are refused where they read it. An outer header
    # that binds gives each scope a field of its own.
    test-a-function-at-a-key-is-one-field-of-the-shared-entry = {
      expr =
        let
          sub =
            { thimble, ... }:
            {
              description = "sub-${thimble}";
            };
        in
        {
          open = (whole ({ ... }: { inherit sub; })).field;
          empty = (whole ({ }: { inherit sub; })).field;
          wholeNamed =
            (whole (
              args@{ ... }:
              {
                inherit sub;
              }
            )).field;
          formals = (whole ({ thimble, ... }: { inherit sub; })).field;
        };
      expected =
        let
          refused = genPrelude.genAttrs thimbles (_: null);
          own = genPrelude.genAttrs thimbles (n: "sub-${n}");
        in
        {
          open = refused;
          empty = refused;
          wholeNamed = own;
          formals = own;
        };
    };

    # A function or a guard that is the whole of what a shared body returns has no place of its own to be an
    # instance of, so what it reads must stand in the outer header: `{ ... }:` refuses it as `{ }:` does (the
    # text is in `../tests-error.nix`). The ways out: take the name outside or bind the argument, or list the
    # function.
    test-a-function-that-is-the-whole-body-is-refused-with-two-ways-out = {
      expr =
        let
          served =
            a:
            let
              s = builtins.tryEval (builtins.deepSeq (tree a) (tree a).served);
            in
            if s.success then s.value else "refused";
          guard = genAspects.guard (world.t.has "thimble") (mark "g");
        in
        {
          function = map served [
            ({ ... }: genMerge.mkIf true inner)
            ({ }: genMerge.mkIf true inner)
            ({ thimble, ... }: genMerge.mkIf true inner)
            ({ ... }: { includes = [ inner ]; })
          ];
          guard = map served [
            ({ ... }: guard)
            ({ }: guard)
            ({ thimble, ... }: guard)
            (args@{ ... }: guard)
          ];
        };
      expected =
        let
          rows = f: [
            "refused"
            "refused"
            (each f)
            (each f)
          ];
        in
        {
          function = rows (n: "in-${n}");
          guard = rows (_: "g");
        };
    };

    # The thimble `d` has two bobbins, and `a` stands there once for each and names `c`. `c` takes nothing, so
    # it is one instance and arrives once, as an aspect that is no function does. While `{ ... }:` was one
    # instance for each scope, `d` had `[ "c" "c" ]`. A `c` that names the bobbin is one for each.
    test-a-shared-aspect-reached-twice-arrives-once = {
      expr =
        let
          twice =
            c:
            let
              s =
                treeWith
                  {
                    bobbins.d = [
                      "v"
                      "w"
                    ];
                  }
                  {
                    a = { bobbin, ... }: { includes = [ "c" ]; };
                    inherit c;
                  };
            in
            {
              inherit (s) instances;
              inherit (s.served) d;
            };
        in
        builtins.mapAttrs (_: twice) {
          open = { ... }: mark "c";
          empty = { }: mark "c";
          bobbin = { bobbin, ... }: mark "c";
        };
      expected = {
        # one `a` for each bobbin, and `c`
        open = {
          instances = 3;
          d = [ "c" ];
        };
        empty = {
          instances = 3;
          d = [ "c" ];
        };
        bobbin = {
          instances = 4;
          d = [
            "c"
            "c"
          ];
        };
      };
    };

    # A nested function asked of the door by its identifier alone, two levels below the one that takes
    # `thimble`: the door applies each level again, and hands every one the names it needs, whatever the level
    # between received. RED while the level above is handed only what the level between received.
    test-a-nested-identifier-answers-past-a-level-that-takes-less = {
      expr =
        let
          below =
            middle:
            let
              f = world.framework {
                modules = [
                  {
                    fw.aspects.outer = { thimble, ... }: { includes = [ (middle { includes = [ last ]; } thimble) ]; };
                  }
                ];
              };
              last = { spool, ... }: { description = "last-${spool}"; };
              ask =
                sources: id:
                f.door {
                  inherit id sources;
                  context = world.ctx;
                };
              only = r: builtins.head (builtins.attrNames r.right.scope);
              id = only (ask world.srcs (only (ask world.srcs (f.node "outer").body.id)));
              elsewhere = ask (world.srcs // { thimble = world.src "elsewhere"; }) id;
            in
            {
              answer = (ask world.srcs id).right.output.description or (world.code (ask world.srcs id));
              elsewhere = world.code elsewhere;
            };
        in
        builtins.mapAttrs (_: below) {
          open = body: _: ({ ... }: body);
          empty = body: _: ({ }: body);
          other = body: _: ({ bobbin, ... }: body);
          whole = body: _: (args: body);
        };
      expected =
        genPrelude.genAttrs
          [
            "open"
            "empty"
            "other"
            "whole"
          ]
          (_: {
            answer = "last-s";
            elsewhere = "source-rebound";
          });
    };

    # The headers that stay as they were: `{ }:` shares already, and a bound argument is an instance per scope.
    test-other-headers-keep-their-instances = {
      expr = builtins.mapAttrs (_: tree) {
        empty = { }: { includes = [ inner ]; };
        whole = args: mark "in-${args.thimble}";
        wholeNamed = args@{ ... }: mark "in-${args.thimble}";
      };
      expected = {
        empty = {
          instances = 4;
          served = each (n: "in-${n}");
        };
        whole = {
          instances = 3;
          served = each (n: "in-${n}");
        };
        wholeNamed = {
          instances = 3;
          served = each (n: "in-${n}");
        };
      };
    };

    # Unread stays unread: `d` and `e` list the shared aspect, and what throws in it is read by nobody who
    # did not ask: not by the function inside it, and not by `f`. `asked` is the control: the same payload,
    # read.
    test-a-throwing-payload-in-a-shared-closure-is-opened-by-no-one-else = {
      expr =
        let
          shared = treeOf (n: if n == "f" then [ "b" ] else [ "a" ]) {
            a =
              { ... }:
              {
                nixos.marks = throw "the payload was read";
                includes = [ inner ];
              };
            b = { ... }: mark "b";
          };
        in
        {
          # one shared, one of `d`'s and one of `e`'s, and `b`
          inherit (shared) instances;
          inherit (shared.served) f;
          asked = (builtins.tryEval (builtins.deepSeq shared.served.d true)).success;
        };
      expected = {
        instances = 4;
        f = [ "b" ];
        asked = false;
      };
    };

    # At a rule position: a name the place supplies anew leaves a `{ ... }:` body as it was, and moves one
    # that binds its argument.
    test-a-new-name-leaves-a-rule-body-alone = {
      expr = {
        open = underANewName ({ ... }: callback "said");
        whole = underANewName (args: callback "said-${args.bobbin or "none"}");
      };
      expected = {
        open = {
          sameId = true;
          answer = "said";
        };
        whole = {
          sameId = false;
          answer = "said-b";
        };
      };
    };
  };
}
