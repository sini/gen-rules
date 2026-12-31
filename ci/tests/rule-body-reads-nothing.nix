# A RULE BODY WRITTEN `{ ... }:` binds nothing. Its identifier says so (`reads = [ ]`) and the door hands it
# nothing, so what it gives rests on no name of its context. An aspect written so keeps `null`: gen-aspects
# makes an instance for each arrival of it, and only that instance says who asked for what it includes.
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
  world = import ./_fixtures/world.nix args;
  mounted = import ./_fixtures/mounted.nix args;
  terminal = import ./_fixtures/terminal.nix args;
  walk = import ../../lib/walk.nix {
    T = genAlgebra.term genIdentity.hashIdentity;
    aspects = genAspects;
    merge = genMerge;
    prelude = genPrelude;
  };
  inherit (builtins)
    attrNames
    attrValues
    concatLists
    concatMap
    fromJSON
    head
    listToAttrs
    mapAttrs
    ;
  # the names a written identifier says are read, at the root of the chain and at its own level
  readsOf =
    id:
    let
      d = fromJSON id;
    in
    (d.declared or d.nested).reads;

  headers = {
    open = { ... }: [ ];
    whole = args: [ ];
    wholeNamed = args@{ ... }: [ ];
    wholeNamedBehind = { ... }@args: [ ];
    empty = { }: [ ];
    one = { thimble, ... }: [ ];
  };
  said = n: {
    ctor = "member";
    kind = "tuck";
    payload.anything = n;
  };
  # `body` at the rule position, asked of the door in one context
  ruled =
    body:
    let
      f = world.framework { modules = [ { fw.rules.p = body; } ]; };
      root = f.config.rules.p.body.id;
      # every identifier below `id`, and what each level answers with its closure at hand and without
      below =
        place: id: captured:
        let
          r = f.door (
            place
            // {
              inherit id;
            }
            // (if captured == null then { } else { inherit captured; })
          );
        in
        if r ? left then
          {
            ids = [ ];
            said = [ r.left.code ];
          }
        else
          let
            deeper = map (k: below place k r.right.scope.${k}) (attrNames r.right.scope);
          in
          {
            ids = attrNames r.right.scope ++ concatMap (x: x.ids) deeper;
            said =
              concatMap (x: if x ? payload then [ x.payload.anything ] else [ ]) r.right.output
              ++ concatMap (x: x.said) deeper;
          };
      last = xs: builtins.elemAt xs (builtins.length xs - 1);
      at = place: below place root null;
      alone =
        place: id:
        let
          r = f.door (place // { inherit id; });
        in
        if r ? left then r.left.code else map (x: x.payload.anything) r.right.output;
    in
    {
      reads = readsOf root;
      ids = place: [ root ] ++ (at place).ids;
      said = place: (at place).said;
      # the innermost identifier written at `from`, asked for at `to` with no closure handed
      asked = from: to: alone to (last (at from).ids);
    };
  place = names: {
    context = names;
    sources = mapAttrs (n: v: world.src "${n}-${v}") names;
  };
  before = place { thimble = "x"; };
  after = place {
    thimble = "x";
    bobbin = "b";
  };
  elsewhere = place { thimble = "y"; };
  # one body in a context and in the same one with a name more
  carried =
    body:
    let
      r = ruled body;
    in
    {
      same = r.ids before == r.ids after;
      said = r.said after;
    };

  # `body` fired at the thimbles `x` and `y`, with the door's plan and without: what is written for each of the two
  # says at its own place, and at the other one. Each holds one callback in a declared slot, below the rules.
  atTwo =
    planned: body:
    let
      c = terminal.mk {
        inherit planned;
        rules.p = body;
      };
      at = t: {
        context.thimble = t;
        sources.thimble = world.src t;
      };
      root = c.cfg.rules.p.body.id;
      step =
        t: call:
        let
          scope = (c.door (at t // call)).right.scope;
          id = head (attrNames scope);
        in
        {
          inherit id;
          captured = scope.${id};
        };
      # the rule at the bottom, and the callback it holds, as written at `t`
      ruleOf =
        t:
        let
          go =
            call:
            let
              next = step t call;
            in
            if builtins.elem "instantiate" (fromJSON next.id).nested.position then call else go next;
        in
        go { id = root; };
      slotOf = t: step t (ruleOf t);
      say = r: if r ? left then r.left.code else r.right.output;
      callback =
        from: to:
        say (
          c.door (
            at to
            // {
              inherit (slotOf from) id;
              args.modules = [ ];
            }
          )
        );
      # the answer of a rule is told by the callback in it, applied where the rule was asked
      rule =
        call: to:
        let
          r = c.door (at to // call);
        in
        if r ? left then r.left.code else (head (attrValues r.right.scope)) { modules = [ ]; };
      routes = from: to: {
        callback = callback from to;
        handed = rule (ruleOf from) to;
        alone = rule { inherit (ruleOf from) id; } to;
      };
    in
    {
      own = map (t: routes t t) [
        "x"
        "y"
      ];
      others = [
        (routes "x" "y")
        (routes "y" "x")
      ];
    };

  # An aspect of the thimble `d`, which has the bobbins `v` and `w`, and of `e`, which has none: what each of the
  # two thimbles is given, by who asked. `a` is listed by both.
  mark = n: { nixos.marks = [ n ]; };
  given =
    aspects:
    let
      e = mounted.framework {
        closed = true;
        modules = [ { inherit aspects; } ];
      };
      cnf = {
        nodeKinds = mounted.D;
        keySemantics.nixos.category = "class";
        aspectModules = [ (genRules.lambdasMount "lambdas") ];
        ref = e.door;
      };
      tree = e.r.config.aspects;
      kindOf = {
        d = "thimble";
        e = "thimble";
        v = "bobbin";
        w = "bobbin";
      };
      r =
        genAspects.instancesFor cnf tree
          {
            suppliers = listToAttrs (
              map (n: {
                name = mounted.src n;
                value.${kindOf.${n}} = n;
              }) (attrNames kindOf)
            );
            containment = mapAttrs (n: key: {
              inherit key;
              parent = if key == "bobbin" then "d" else null;
              identity = mounted.src n;
              marked = false;
              bindings = { };
            }) kindOf;
            cuts = { };
          }
          (
            genPrelude.genAttrs [ "d" "e" ] (n: {
              members = [ (genAspects.graphFacts cnf tree).nodeIdOf.a ];
              sources.thimble = mounted.src n;
            })
          );
      listed = x: map (key: { inherit key; }) (concatLists (attrValues x));
      reached =
        n:
        map (x: r.vertices.${x.key}.entry) (
          builtins.genericClosure {
            startSet = listed r.reaches.${n};
            operator = x: listed (r.nestedAt.${n}.${x.key} or { });
          }
        );
      # what a function gives in place, inside its own instance, stands in that instance's list
      contentOf =
        entry:
        (if (entry.nixos or null) == null then [ ] else [ entry.nixos ])
        ++ concatMap contentOf (
          builtins.filter (x: builtins.isAttrs x && !(mounted.isGuard x)) (entry.includes or [ ])
        );
      marksOf =
        modules:
        (genMerge.evalModuleTree { } (
          [
            {
              options.marks = genMerge.mkOption {
                type = genMerge.types.listOf genMerge.types.str;
                default = [ ];
              };
            }
          ]
          ++ modules
        )).config.marks;
    in
    genPrelude.genAttrs [ "d" "e" ] (
      n: builtins.sort builtins.lessThan (marksOf (concatMap contentOf (reached n)))
    );
  # `c` for the bobbin `v` alone, and for both
  forOne = { bobbin, ... }: { includes = if bobbin == "v" then [ "c" ] else [ ]; };
  forBoth = { bobbin, ... }: { includes = [ "c" ]; };
  own = { bobbin, ... }: mark bobbin;
in
{
  flake.tests.rule-body-reads-nothing = {
    # The reader's own answer. A functor can publish no arguments over a lambda that takes some.
    test-which-header-binds-nothing = {
      expr =
        let
          of = f: (walk.patternOf f).bindsNothing or false;
        in
        mapAttrs (_: of) (
          headers
          // {
            functorOpen.__functor = _: { ... }: 1;
            functorWhole.__functor = _: args: 1;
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
          }
        );
      expected = {
        open = true;
        whole = false;
        wholeNamed = false;
        wholeNamedBehind = false;
        empty = false;
        one = false;
        functorOpen = true;
        functorWhole = false;
        functorSilent = false;
      };
    };

    # One function value at both positions. RED at the rule while an open pattern alone decides; RED at the
    # aspect as soon as the answer is given there too.
    test-a-rules-identifier-says-it-and-an-aspects-does-not = {
      expr =
        let
          f = world.framework {
            modules = [
              {
                fw.rules = headers;
                fw.aspects = headers;
              }
            ];
          };
          inner = body: map readsOf (builtins.tail ((ruled body).ids before));
        in
        {
          rules = mapAttrs (n: _: readsOf f.config.rules.${n}.body.id) headers;
          aspects = mapAttrs (n: _: readsOf f.config.aspects.${n}.body.id) headers;
          insideARule = inner ({ thimble, ... }: [ ({ ... }: [ ]) ]);
          insideAnAspect =
            let
              g = world.framework {
                modules = [ { fw.aspects.p = { thimble, ... }: { includes = [ ({ ... }: { }) ]; }; } ];
              };
            in
            map readsOf (attrNames (g.door (before // { id = g.config.aspects.p.body.id; })).right.scope);
        };
      expected =
        let
          others = {
            whole = null;
            wholeNamed = null;
            wholeNamedBehind = null;
            empty = [ ];
            one = [ "thimble" ];
          };
        in
        {
          rules = others // {
            open = [ ];
          };
          aspects = others // {
            open = null;
          };
          insideARule = [ [ ] ];
          insideAnAspect = [ null ];
        };
    };

    # A context gains a name. RED for the first two while the body is counted as given its whole context: the
    # rules inside it are written anew.
    test-a-name-more-leaves-the-rules-inside-alone = {
      expr = mapAttrs (_: carried) {
        open = { ... }: [ ({ thimble, ... }: [ (said "n-${thimble}") ]) ];
        openTwice = { ... }: [ ({ ... }: [ ({ thimble, ... }: [ (said "n-${thimble}") ]) ]) ];
        plain = { ... }: [ (said "n") ];
        inside = { thimble, ... }: [ ({ ... }: [ (said "n-${thimble}") ]) ];
        empty = { }: [ ({ thimble, ... }: [ (said "n-${thimble}") ]) ];
        # the control: this one may have read the new name
        whole = args: [ ({ thimble, ... }: [ (said "n-${args.bobbin}") ]) ];
      };
      expected =
        let
          kept = n: {
            same = true;
            said = [ n ];
          };
        in
        {
          open = kept "n-x";
          openTwice = kept "n-x";
          plain = kept "n";
          inside = kept "n-x";
          empty = kept "n-x";
          whole = {
            same = false;
            said = [ "n-b" ];
          };
        };
    };

    # A rule asked for by its identifier alone says what it says with its closure at hand, whatever stands
    # between it and the root. RED for `empty`, `narrower` and `optional` while the outer is handed only what the
    # level between recorded. Asked for at another place, it is refused if a level above it took a name there, and
    # answers for that place if none did.
    test-a-rule-asked-for-alone-says-the-same = {
      expr =
        let
          rule = { thimble, ... }: [ (said "n-${thimble}") ];
          both =
            body:
            let
              r = ruled body;
            in
            {
              same = r.asked before before == r.said before;
              elsewhere = r.asked before elsewhere;
            };
        in
        mapAttrs (_: both) {
          open = { ... }: [ rule ];
          openBelowAName = { thimble, ... }: [ ({ ... }: [ rule ]) ];
          empty = { thimble, ... }: [ ({ }: [ rule ]) ];
          narrower = { thimble, ... }: [ ({ thimble, ... }: [ ({ ... }: [ rule ]) ]) ];
          optional = args: [
            (
              {
                spool ? null,
                ...
              }:
              [ rule ]
            )
          ];
        };
      expected = {
        open = {
          same = true;
          elsewhere = [ "n-y" ];
        };
        openBelowAName = {
          same = true;
          elsewhere = "source-rebound";
        };
        empty = {
          same = true;
          elsewhere = "source-rebound";
        };
        narrower = {
          same = true;
          elsewhere = "source-rebound";
        };
        optional = {
          same = true;
          elsewhere = "source-rebound";
        };
      };
    };

    # What was written for `x` is refused at `y`, by every way to it: a callback in a slot, a rule handed with its
    # closure, a rule asked for alone, with the door's plan and without. The level that took the name stands above
    # a body that receives nothing, so the names of the whole chain are compared. RED for `callback` and `handed`
    # while a rule is held to what it recorded itself: `y` is then told `x`'s.
    test-what-was-written-for-one-is-refused-at-another = {
      expr =
        let
          told = thimble: [
            (terminal.realize { instantiate = { modules }: "for ${thimble}"; })
          ];
          below = middle: { thimble, ... }: [ (middle [ (middle (told thimble)) ]) ];
          bodies = {
            open = below (x: { ... }: x);
            empty = below (x: { }: x);
            openBelowEmpty = { }: [ (below (x: { ... }: x)) ];
            emptyBelowEmpty = { }: [ (below (x: { }: x)) ];
          };
        in
        genPrelude.genAttrs [ "planned" "bare" ] (arm: mapAttrs (_: atTwo (arm == "planned")) bodies);
      expected =
        let
          all = v: {
            callback = v;
            handed = v;
            alone = v;
          };
          row = {
            own = [
              (all "for x")
              (all "for y")
            ];
            others = [
              (all "source-rebound")
              (all "source-rebound")
            ];
          };
          rows = {
            open = row;
            empty = row;
            openBelowEmpty = row;
            emptyBelowEmpty = row;
          };
        in
        {
          planned = rows;
          bare = rows;
        };
    };

    # Below bodies that take nothing, a rule has one identifier for both places, and answers for the one it is asked
    # at. The callback in it was still written for one. RED for `alone` with a plan if the row of the root answers:
    # the root takes nothing, so both places have one row, and it holds the rule as applied at `x`.
    test-a-rule-that-belongs-to-no-place-answers-where-it-is-asked = {
      expr =
        let
          told = { thimble, ... }: [
            (terminal.realize { instantiate = { modules }: "for ${thimble}"; })
          ];
          bodies = {
            open = { ... }: [ told ];
            empty = { }: [ told ];
            openBelowEmpty = { }: [ ({ ... }: [ told ]) ];
            emptyBelowOpen = { ... }: [ ({ }: [ told ]) ];
            belowAnother =
              {
                spool ? null,
                ...
              }:
              [ ({ ... }: [ told ]) ];
          };
        in
        genPrelude.genAttrs [ "planned" "bare" ] (arm: mapAttrs (_: atTwo (arm == "planned")) bodies);
      expected =
        let
          all = v: {
            callback = v;
            handed = v;
            alone = v;
          };
          at = v: all v // { callback = "source-rebound"; };
          row = {
            own = [
              (all "for x")
              (all "for y")
            ];
            others = [
              (at "for y")
              (at "for x")
            ];
          };
          rows = genPrelude.genAttrs [
            "open"
            "empty"
            "openBelowEmpty"
            "emptyBelowOpen"
            "belowAnother"
          ] (_: row);
        in
        {
          planned = rows;
          bare = rows;
        };
    };

    # The same of a function in an aspect, three levels down. One written for another scope is refused.
    test-a-function-asked-for-alone-says-the-same = {
      expr =
        let
          say = r: if r ? left then r.left.code else r.right.output.description;
          both =
            outer: middle:
            let
              f = world.framework {
                modules = [ { fw.aspects.p = outer { includes = [ (middle { includes = [ last ]; }) ]; }; } ];
              };
              last = { spool, thimble, ... }: { description = "last-${thimble}-${spool}"; };
              ask =
                sources: rest:
                f.door (
                  {
                    inherit sources;
                    context = world.ctx;
                  }
                  // rest
                );
              only = r: {
                id = head (attrNames r.right.scope);
                captured = head (attrValues r.right.scope);
              };
              inner = only (ask world.srcs (only (ask world.srcs { id = f.config.aspects.p.body.id; })));
            in
            {
              hand = say (ask world.srcs inner);
              alone = say (ask world.srcs { inherit (inner) id; });
              elsewhere = say (ask (world.srcs // { thimble = world.src "elsewhere"; }) { inherit (inner) id; });
            };
          heads = {
            open = x: ({ ... }: x);
            empty = x: ({ }: x);
            narrower = x: ({ bobbin, ... }: x);
            optional =
              x:
              (
                {
                  bobbin ? null,
                  ...
                }:
                x
              );
            whole = x: (args: x);
          };
          every = outer: mapAttrs (_: both outer) heads;
        in
        {
          belowAName = every (x: ({ thimble, ... }: x));
          belowAWhole = every heads.whole;
          belowAnOpen = every heads.open;
        };
      expected =
        let
          rows =
            genPrelude.genAttrs
              [
                "open"
                "empty"
                "narrower"
                "optional"
                "whole"
              ]
              (_: {
                hand = "last-x-s";
                alone = "last-x-s";
                elsewhere = "source-rebound";
              });
        in
        {
          belowAName = rows;
          belowAWhole = rows;
          belowAnOpen = rows;
        };
    };

    # WHO ASKED. The bobbin `v` alone brings `c`, and `c` names a function of the bobbin: only `v` gets it. RED
    # (`d` has `v` and `w`) if `{ ... }:` is one instance for all: the instance does not say which bobbin
    # asked. The controls: both ask, and a function written in place.
    test-an-aspect-gives-only-to-who-asked = {
      expr = mapAttrs (_: given) {
        named = {
          a = forOne;
          c = { ... }: { includes = [ "own" ]; };
          inherit own;
        };
        namedTwoDown = {
          a = forOne;
          c = { ... }: { includes = [ "c2" ]; };
          c2 = { ... }: { includes = [ "own" ]; };
          inherit own;
        };
        inPlace = {
          a = forOne;
          c = { ... }: { includes = [ own ]; };
        };
        both = {
          a = forBoth;
          c = { ... }: { includes = [ "own" ]; };
          inherit own;
        };
        # what it says of itself comes once for each that asked
        content = {
          a = forBoth;
          c = { ... }: mark "c";
        };
      };
      expected = {
        named = {
          d = [ "v" ];
          e = [ ];
        };
        namedTwoDown = {
          d = [ "v" ];
          e = [ ];
        };
        inPlace = {
          d = [ "v" ];
          e = [ ];
        };
        both = {
          d = [
            "v"
            "w"
          ];
          e = [ ];
        };
        content = {
          d = [
            "c"
            "c"
          ];
          e = [ ];
        };
      };
    };
  };
}
