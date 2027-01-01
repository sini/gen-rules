# A RULE'S HEADER, WRITTEN OR PUBLISHED. `{ __functor; __functionArgs; }` (nixpkgs' `setFunctionArgs`, and every
# wrapper that keeps a function's header) is a function as any other at a rule position: the same condition, the
# same identifiers, the same answers. The header is its author's word on what the function is handed.
{
  genRules,
  genAlgebra,
  genIdentity,
  genMerge,
  genPrelude,
  ...
}@args:
let
  world = import ./_fixtures/world.nix args;
  terminal = import ./_fixtures/terminal.nix args;
  inherit (builtins)
    attrNames
    attrValues
    concatMap
    fromJSON
    isAttrs
    isList
    length
    mapAttrs
    tryEval
    ;
  inherit (genPrelude) functionArgs;
  t = (genAlgebra.term genIdentity.hashIdentity).term;
  publish = header: f: {
    __functor = _: f;
    __functionArgs = header;
  };
  # what a wrapper that keeps the header makes of a function
  kept = f: publish (functionArgs f) f;
  say = text: {
    ctor = "deliver";
    payload = { inherit text; };
  };

  load =
    modules:
    world.framework {
      inherit modules;
      ruleContract = {
        emits = [ "delivery" ];
        binds = null;
        suppresses = null;
      };
    };
  framework = rules: load [ { fw = { inherit rules; }; } ];
  # Two places, two givers of the bobbin at each, and a place where nobody gives it.
  places =
    concatMap
      (
        thimble:
        map
          (bobbin: {
            context = {
              inherit thimble;
            }
            // (if bobbin == null then { } else { inherit bobbin; });
            sources = {
              thimble = world.src thimble;
            }
            // (if bobbin == null then { } else { bobbin = world.src "${thimble}-${bobbin}"; });
          })
          [
            null
            "a"
            "b"
          ]
      )
      [
        "left"
        "right"
      ];
  # everything the door answers for `id` at `place`, the rules inside included
  told =
    f: place: id: captured:
    let
      r = f.door (place // { inherit id captured; });
    in
    if r ? left then
      [ r.left.code ]
    else
      concatMap (
        x: if x ? payload then [ x.payload.text ] else told f place x.body.id r.right.scope.${x.body.id}
      ) r.right.output;
  ask =
    f: rule: place:
    if rule ? body then told f place rule.body.id null else [ "no rule" ];
  here = {
    context = world.ctx;
    sources = world.srcs;
  };
  # one function as two rules, asked at every place: their clauses, and what each says
  asked =
    body:
    let
      f = framework {
        one = body;
        two = body;
      };
      ids =
        place: id: captured:
        let
          r = f.door (place // { inherit id captured; });
        in
        if r ? left then
          [ ]
        else
          concatMap (k: [ k ] ++ ids place k r.right.scope.${k}) (attrNames r.right.scope);
    in
    mapAttrs (_: rule: {
      clause = if rule ? body then { inherit (rule) when body; } else "no rule";
      said = map (ask f rule) places;
      inside = if rule ? body then map (place: ids place rule.body.id null) places else [ ];
    }) f.config.rules;
  # one function as the only rule, at `thimble = "x"` and `bobbin = "b"`, or that the loader refuses it
  outcome =
    body:
    let
      f = framework { r = body; };
      r = tryEval (builtins.seq f.config.rules.r f.config.rules.r);
    in
    if r.success then ask f r.value here else [ "refused" ];
  readsOf = rule: if rule ? body then (fromJSON rule.body.id).declared.reads else "no rule";

  # modules lowered each under its key, over one path that holds a list of rules
  listed =
    keyOf: modules:
    (genMerge.evalModuleTree { } (
      [
        {
          options.lambdas = genRules.lambdas;
          options.rules = genMerge.mkOption { type = genMerge.types.listOf genMerge.types.raw; };
        }
      ]
      ++ builtins.genList (
        i:
        genRules.defunctionalize {
          cnf = {
            nodeKinds = null;
            moduleArgs = { };
          };
          key = keyOf i;
          lambdasPath = [ "lambdas" ];
          rulePaths = [
            {
              path = [ "rules" ];
              contract = {
                emits = [ "delivery" ];
                binds = null;
                suppresses = null;
              };
            }
          ];
        } (builtins.elemAt modules i)
      ) (length modules)
    )).config;
  # two modules, one rule each at the first position of the path: what both say at two thimbles
  beside =
    keyOf: one: two:
    let
      c = listed keyOf [
        { rules = [ one ]; }
        { rules = [ two ]; }
      ];
      door = genRules.mkApply {
        cnf = {
          nodeKinds = null;
          moduleArgs = { };
        };
        inherit (c) lambdas;
      };
      said = concatMap (
        rule:
        map (
          place: if rule ? body then told { inherit door; } place rule.body.id null else [ "no rule" ]
        ) places
      ) c.rules;
      r = tryEval (builtins.deepSeq said said);
    in
    if r.success then r.value else "refused";

  # a rule inside a rule names its bobbin, and a callback in its slot returns the one it holds: what each says,
  # with no plan, so that the callback is found by applying the rules again
  callbackOf =
    inner:
    let
      c = terminal.mk {
        planned = false;
        rules.p = { thimble, ... }: [ inner ];
      };
      at =
        bobbin:
        let
          ask =
            x:
            (c.door (
              {
                context = {
                  thimble = "x";
                  inherit bobbin;
                };
                sources = {
                  thimble = world.src "x";
                  bobbin = world.src bobbin;
                };
              }
              // x
            )).right;
          outer = ask { inherit (c.cfg.rules.p.body) id; };
          id = builtins.head (attrNames outer.scope);
          said =
            (builtins.head
              (ask {
                inherit id;
                captured = outer.scope.${id};
              }).output
            ).target;
        in
        {
          rule = said.name;
          callback =
            (ask {
              inherit (said.instantiate) id;
              args.modules = [ ];
            }).output;
        };
    in
    if (c.cfg.rules.p ? body) then
      map at [
        "b0"
        "b1"
      ]
    else
      "no rule";
  slot = bobbin: [
    {
      ctor = "realize";
      target = {
        name = bobbin;
        instantiate = _: bobbin;
      };
    }
  ];
  bothPens =
    map
      (b: {
        rule = b;
        callback = b;
      })
      [
        "b0"
        "b1"
      ];

  absentOr = v: if v == null then "none" else v;
  required = { thimble, ... }: [ (say thimble) ];
  optional =
    {
      thimble,
      bobbin ? null,
      ...
    }:
    [ (say "${thimble}-${absentOr bobbin}") ];
  inside = { thimble, ... }: [ ({ bobbin, ... }: [ (say "in-${bobbin}") ]) ];
  bodies = {
    inherit required optional inside;
    two = { thimble, bobbin, ... }: [ (say "${thimble}-${bobbin}") ];
    closed = { thimble, bobbin }: [ (say "${thimble}-${bobbin}") ];
    nothing = { }: [ (say "nothing") ];
    nothingOpen = { ... }: [ (say "nothing") ];
    bound = all@{ thimble, ... }: [ (say (toString (attrNames all))) ];
  };
in
{
  flake.tests.published-header = {
    # RED while a published header is carried unlowered. `twice` is a wrapper of a wrapper, `bare` a functor that
    # publishes nothing, `behind` a header over a bare name, which is handed what the header says.
    test-written-and-published-answer-alike = {
      expr =
        mapAttrs (_: f: {
          kept = asked (kept f) == asked f;
          twice = asked (publish (functionArgs f) (kept f)) == asked f;
          bare = asked { __functor = _: f; } == asked f;
          nested = asked { __functor.__functor = _: _: f; } == asked f;
        }) bodies
        // {
          inside = {
            kept = asked (kept inside) == asked inside;
            published =
              asked ({ thimble, ... }: [ (kept ({ bobbin, ... }: [ (say "in-${bobbin}") ])) ]) == asked inside;
          };
          behind = asked (publish (functionArgs optional) (ctx: optional ctx)) == asked optional;
          said = (asked (kept optional)).two.said;
        };
      expected =
        mapAttrs (_: _: {
          kept = true;
          twice = true;
          bare = true;
          nested = true;
        }) bodies
        // {
          inside = {
            kept = true;
            published = true;
          };
          behind = true;
          said = map (x: [ x ]) [
            "left-none"
            "left-a"
            "left-b"
            "right-none"
            "right-a"
            "right-b"
          ];
        };
    };
    # The author's word: an optional name left out is never handed on, is in no identifier and takes its default.
    # RED while the lambda is asked for its names beside the header.
    test-an-optional-name-left-out-takes-its-default = {
      expr =
        let
          of = body: {
            said = map builtins.head (asked body).one.said;
            reads = readsOf (framework { r = body; }).config.rules.r;
          };
        in
        {
          named = of optional;
          leftOut = of (publish { thimble = false; } optional);
          silent = of (
            publish { } (
              {
                bobbin ? null,
                ...
              }:
              [ (say (absentOr bobbin)) ]
            )
          );
          silentBound = of (
            publish { } (
              all@{
                bobbin ? null,
                ...
              }:
              [ (say (toString (attrNames all))) ]
            )
          );
        };
      expected = {
        named = {
          said = [
            "left-none"
            "left-a"
            "left-b"
            "right-none"
            "right-a"
            "right-b"
          ];
          reads = [
            "bobbin"
            "thimble"
          ];
        };
        leftOut = {
          said = [
            "left-none"
            "left-none"
            "left-none"
            "right-none"
            "right-none"
            "right-none"
          ];
          reads = [ "thimble" ];
        };
        silent = {
          said = genPrelude.genList (_: "none") 6;
          reads = [ ];
        };
        silentBound = {
          said = genPrelude.genList (_: "") 6;
          reads = [ ];
        };
      };
    };
    # A bare name is handed the published names and no more. A header that says no name over one is `args:`.
    test-a-header-over-a-bare-name = {
      expr = {
        handed = outcome (publish { thimble = false; } (a: [ (say (toString (attrNames a))) ]));
        reads = readsOf (framework { r = publish { } (a: [ ]); }).config.rules.r;
        primop =
          ask (framework { r = publish { thimble = false; } (builtins.getAttr "thimble"); })
            (framework {
              r = publish { thimble = false; } (builtins.getAttr "thimble");
            }).config.rules.r
            {
              context.thimble = [ (say "primop") ];
              sources.thimble = world.src "p";
            };
      };
      expected = {
        handed = [ "thimble" ];
        reads = null;
        primop = [ "primop" ];
      };
    };
    # The lambda has to be one that can be called by its header.
    test-a-header-the-lambda-cannot-be-called-by-is-refused = {
      expr = mapAttrs (_: outcome) {
        leavesOutARequired = publish { } required;
        callsItOptional = publish { thimble = true; } required;
        namesMoreThanAClosedOneTakes = publish {
          thimble = false;
          bobbin = true;
        } ({ thimble }: [ (say thimble) ]);
        namesMoreThanNothing = publish { thimble = false; } ({ }: [ ]);
        requiresAnOptional = publish {
          thimble = false;
          bobbin = false;
        } optional;
        namesMoreThanAnOpenOneTakes = publish {
          thimble = false;
          bobbin = false;
        } required;
        functorIsNoFunction = {
          __functor = 5;
          __functionArgs = { };
        };
        leadsToNoLambda.__functor = _: 5;
        neverEnds.__functor = self: self;
        argsNoMap = publish 5 required;
        argsNoBooleans = publish { thimble = 5; } required;
        primopWithoutHeader.__functor = _: builtins.attrNames;
      };
      expected = {
        leavesOutARequired = [ "refused" ];
        callsItOptional = [ "refused" ];
        namesMoreThanAClosedOneTakes = [ "refused" ];
        namesMoreThanNothing = [ "refused" ];
        requiresAnOptional = [ "x-b" ];
        namesMoreThanAnOpenOneTakes = [ "x" ];
        functorIsNoFunction = [ "refused" ];
        leadsToNoLambda = [ "refused" ];
        neverEnds = [ "refused" ];
        argsNoMap = [ "refused" ];
        argsNoBooleans = [ "refused" ];
        primopWithoutHeader = [ "refused" ];
      };
    };
    # inside a rule's result the door refuses it, with the position in the message
    test-a-header-refused-inside-a-rule = {
      expr =
        let
          f = framework {
            r =
              { thimble, ... }:
              [
                (say "s")
                (publish { } required)
              ];
          };
          r = f.door (here // { inherit (f.config.rules.r.body) id; });
        in
        {
          code = r.left.code or "answered";
          at = builtins.match ".*leaves out.*thimble.*at \\[1]" (r.left.witness.message or "") != null;
        };
      expected = {
        code = "rule-codomain";
        at = true;
      };
    };
    # Every shape a rule path takes, and two modules that state one path: each module's rules stand under its key.
    test-every-place-of-a-rule = {
      expr =
        let
          bare =
            place: f:
            let
              c = listed (i: "m${toString i}") (place f);
            in
            {
              clauses = map (r: if r ? body then r.body.id else "no rule") (flat c.rules);
              registered = genRules.registrations c.lambdas;
            };
          flat = concatMap (
            v:
            if isList v then
              flat v
            else if isAttrs v && !(v ? body || v ? __functor) then
              attrValues v
            else
              [ v ]
          );
          at =
            place:
            let
              published = bare place (kept required);
            in
            {
              same = published == bare place required;
              rules = length published.clauses;
              registered = length published.registered;
            };
        in
        mapAttrs (_: at) {
          list = f: [
            {
              rules = [
                f
                f
              ];
            }
          ];
          under = f: [ { rules = genMerge.mkIf true (genMerge.mkForce [ f ]); } ];
          moduleResult = f: [
            (
              { ... }:
              {
                rules = [ f ];
              }
            )
          ];
          imported = f: [ { imports = [ { rules = [ f ]; } ]; } ];
          twoModules = f: [
            { rules = [ f ]; }
            { rules = [ f ]; }
          ];
        };
      expected =
        let
          n = k: {
            same = true;
            rules = k;
            registered = k;
          };
        in
        {
          list = n 2;
          under = n 1;
          moduleResult = n 1;
          imported = n 1;
          twoModules = n 2;
        };
    };
    # a path that holds one rule and no collection
    test-a-lone-rule-at-its-path = {
      expr =
        let
          of =
            f:
            let
              c = load [ { fw.rules.r = f; } ];
              lone = (
                genRules.defunctionalize {
                  inherit (c) cnf;
                  key = "lone";
                  lambdasPath = [ "lambdas" ];
                  rulePaths = [
                    {
                      path = [ "rule" ];
                      contract = {
                        emits = [ ];
                        binds = null;
                        suppresses = null;
                      };
                    }
                  ];
                } { rule = f; }
              );
              # the loader's own module, read without an evaluation
              defs = (builtins.head lone.imports).config.contents;
            in
            (builtins.head defs).rule.body or "no rule";
        in
        of (kept required) == of required && of required ? id;
      expected = true;
    };
    # One key at one position names one rule, its header written or published. RED while the two kinds of record pass
    # each other by: one rule was lost and the other fired twice.
    test-two-modules-under-one-key-are-refused = {
      expr =
        let
          a = { thimble, ... }: [ (say "a-${thimble}") ];
          b = { thimble, ... }: [ (say "b-${thimble}") ];
          other = { bobbin, ... }: [ (say "b-${bobbin}") ];
          one = beside (_: "one");
        in
        {
          writtenFirst = one a (kept b);
          publishedFirst = one (kept a) b;
          bothWritten = one a b;
          bothPublished = one (kept a) (kept b);
          otherHeaderPublished = one a (kept other);
          otherHeaderWritten = one (kept a) other;
          # the control: each under its own key
          ownKeys = builtins.sort builtins.lessThan (builtins.concatLists (beside toString a (kept b)));
        };
      expected = {
        writtenFirst = "refused";
        publishedFirst = "refused";
        bothWritten = "refused";
        bothPublished = "refused";
        otherHeaderPublished = "refused";
        otherHeaderWritten = "refused";
        ownKeys = [
          "a-left"
          "a-left"
          "a-left"
          "a-right"
          "a-right"
          "a-right"
          "b-left"
          "b-left"
          "b-left"
          "b-right"
          "b-right"
          "b-right"
        ];
      };
    };
    # RED while the rules are applied again as they were published, and not in one step.
    test-a-callback-below-a-wrapped-rule-says-what-its-rule-says = {
      expr =
        let
          inner =
            {
              bobbin ? "none",
              ...
            }:
            slot bobbin;
        in
        {
          written = callbackOf inner;
          once = callbackOf (kept inner);
          twice = callbackOf (kept (kept inner));
        };
      expected = {
        written = bothPens;
        once = bothPens;
        twice = bothPens;
      };
    };
    # RED by an abort that nothing catches.
    test-a-callback-below-a-wrapped-rule-that-requires-a-name = {
      expr =
        let
          inner = { bobbin, ... }: slot bobbin;
        in
        {
          written = callbackOf inner;
          twice = callbackOf (kept (kept inner));
        };
      expected = {
        written = bothPens;
        twice = bothPens;
      };
    };
    test-two-headers-over-one-function-are-two-rules = {
      expr =
        let
          f = a: [ (say (toString (attrNames a))) ];
          g = framework {
            one = publish { thimble = false; } f;
            two = publish {
              thimble = false;
              bobbin = false;
            } f;
          };
        in
        {
          said = mapAttrs (_: rule: ask g rule here) g.config.rules;
          registered = length (genRules.registrations g.config.lambdas);
        };
      expected = {
        said = {
          one = [ "thimble" ];
          two = [ "bobbin thimble" ];
        };
        registered = 2;
      };
    };
    # RED while a header is read to find another rule.
    test-an-unread-header-costs-its-own-rule-only = {
      expr =
        mapAttrs
          (
            _: bad:
            let
              f = framework {
                inherit bad;
                good = required;
                published = kept required;
              };
            in
            {
              good = ask f f.config.rules.good here;
              published = ask f f.config.rules.published here;
            }
          )
          {
            header = publish (throw "header") required;
            headerAborts = publish (abort "header") required;
            functor.__functor = throw "functor";
            name = publish { thimble = throw "name"; } required;
            misfit = publish { } required;
          };
      expected =
        genPrelude.genAttrs
          [
            "header"
            "headerAborts"
            "functor"
            "name"
            "misfit"
          ]
          (_: {
            good = [ "x" ];
            published = [ "x" ];
          });
    };
    # A body that aborts stands beside its clause, its condition, its identifier and its registration, all read.
    test-the-body-is-not-run-for-its-header = {
      expr =
        let
          body = { thimble, ... }: abort "body";
          of =
            f:
            let
              c = (framework { r = f; }).config;
            in
            {
              rule = if c.rules.r ? body then c.rules.r else "no rule";
              registered = genRules.registrations c.lambdas;
            };
        in
        builtins.deepSeq (of (kept body)) (of (kept body) == of body);
      expected = true;
    };
    # gen-program's clauses come first, called or not, and a guard leaf and a module function are no rule.
    test-what-is-no-rule-stays-what-it-is = {
      expr =
        let
          callable.__functor = _: required;
          rules = {
            registered = genAlgebra.mkIntensional genIdentity.hashIdentity {
              revision = 1;
              members.stitch = _: required;
            } "stitch" { };
            declaration = say "s" // callable;
            lowered = {
              when = t.always;
              body = t.ref "r";
            };
            leaf = world.aspects.guard t.always (t.ref "r");
            written = { lib, ... }: [ ];
            published = kept ({ lib, ... }: [ ]);
          };
          out = framework rules;
        in
        {
          carried = {
            registered = out.config.rules.registered.ctor or "lowered";
            declaration = out.config.rules.declaration.payload or "lowered";
            lowered = out.config.rules.lowered == rules.lowered;
            leaf = out.config.rules.leaf == rules.leaf;
          };
          moduleFunctions = [
            (out.config.rules.written ? body)
            (out.config.rules.published ? body)
          ];
          registered = genRules.registrations out.config.lambdas;
        };
      expected = {
        carried = {
          registered = "stitch";
          declaration.text = "s";
          lowered = true;
          leaf = true;
        };
        moduleFunctions = [
          false
          false
        ];
        registered = [ ];
      };
    };
    # the door's plan finds a published root, and without the plan it is found as well
    test-a-planned-door-answers-it = {
      expr =
        let
          rule =
            { thimble, ... }:
            [
              {
                ctor = "realize";
                target.instantiate = { modules, ... }: "built-${thimble}";
              }
            ];
          at =
            planned: body:
            let
              c = terminal.mk {
                inherit planned;
                rules.p = body;
              };
              root = c.cfg.rules.p;
              place = {
                context.thimble = "x";
                sources.thimble = world.src "x";
              };
              r = c.door (place // { inherit (root.body) id; });
            in
            if !(root ? body) then
              "no rule"
            else if r ? left then
              r.left.code
            else
              map (
                id:
                (c.door (
                  place
                  // {
                    inherit id;
                    args.modules = [ ];
                  }
                )).right.output
              ) (attrNames r.right.scope);
        in
        {
          planned = at true (kept rule);
          unplanned = at false (kept rule);
        };
      expected = {
        planned = [ "built-x" ];
        unplanned = [ "built-x" ];
      };
    };
  };
}
