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
  terminal = import ./_fixtures/terminal.nix args;
  walk = import ../../lib/walk.nix {
    T = genAlgebra.term genIdentity.hashIdentity;
    aspects = genAspects;
    merge = genMerge;
    prelude = genPrelude;
  };
  t = genMerge.types;
  reads = f: (walk.patternOf f).reads;

  mark = n: { nixos.marks = [ n ]; };
  inner = { thimble, ... }: mark "in-${thimble}";
  thimbles = [
    "d"
    "e"
    "f"
  ];
  # `aspects` listed by the three thimbles, each at the names `lists` gives it: how many instances the
  # three have together, and what each is served.
  treeOf =
    lists: aspects:
    let
      e = m.framework {
        closed = true;
        modules = [ { inherit aspects; } ];
      };
      cnf = {
        nodeKinds = m.D;
        keySemantics.nixos.category = "class";
        aspectModules = [ (genRules.lambdasMount "lambdas") ];
        ref = e.door;
      };
      tree = e.r.config.aspects;
      inherit (genAspects.graphFacts cnf tree) nodeIdOf;
      r =
        genAspects.instancesFor cnf tree
          {
            suppliers = builtins.listToAttrs (
              map (n: {
                name = m.src n;
                value.thimble = n;
              }) thimbles
            );
            containment = { };
            cuts = { };
          }
          (
            genPrelude.genAttrs thimbles (n: {
              members = map (a: nodeIdOf.${a}) (lists n);
              sources.thimble = m.src n;
            })
          );
      listed = x: builtins.concatLists (builtins.attrValues x);
      # What a function gives in place, inside its own instance, stands in that instance's list.
      contentOf =
        entry:
        (if (entry.nixos or null) == null then [ ] else [ entry.nixos ])
        ++ builtins.concatMap contentOf (
          builtins.filter (x: builtins.isAttrs x && !(m.isGuard x)) (entry.includes or [ ])
        );
      contentAt =
        n:
        builtins.concatMap (x: contentOf r.vertices.${x.key}.entry) (
          builtins.genericClosure {
            startSet = map (key: { inherit key; }) (listed r.reaches.${n});
            operator = x: map (key: { inherit key; }) (listed (r.nestedAt.${n}.${x.key} or { }));
          }
        );
      marksOf =
        modules:
        (genMerge.evalModuleTree { } (
          [
            {
              options.marks = genMerge.mkOption {
                type = t.listOf t.str;
                default = [ ];
              };
            }
          ]
          ++ modules
        )).config.marks;
    in
    {
      # the field `sub` of the entry each thimble reaches at `a`, or `null` where the read is refused
      field = genPrelude.genAttrs thimbles (
        n:
        let
          read = builtins.tryEval r.vertices.${builtins.head (listed r.reaches.${n})}.entry.sub.description;
        in
        if read.success then read.value else null
      );
      instances = builtins.length (builtins.attrNames r.instantiates);
      served = genPrelude.genAttrs thimbles (n: marksOf (contentAt n));
    };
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
