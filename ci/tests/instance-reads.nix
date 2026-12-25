# WHAT AN ASPECT MODULE READS OF A FUNCTION INSIDE A FUNCTION. The outer function's instance is shared by every reader its
# arguments cover, and a module that reads the inner function's result writes into that instance. So the instance takes
# what the inner one reads, where the reader binds it: each reader gets its own (den-hoag-m4ows). RED before: `two` read
# `v1`, the value of the reader that sorts first.
{
  genAspects,
  genMerge,
  genPrelude,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (genMerge) mkIf mkOption mkDefault;
  t = genMerge.types;
  list = o: mkOption ({ type = t.listOf t.str; } // o);
  src = m.src;
  # two readers with one `thimble` and a `bobbin` each, and one without
  readers = {
    one = "v1";
    two = "v2";
  };
  relationOf =
    names: extra: modules:
    let
      f = m.framework {
        inherit extra modules;
        cnf.keySemantics = {
          nixos.category = "class";
          chan = {
            category = "channel";
            option = list { default = [ ]; };
          };
          told = {
            category = "channel";
            option = list { default = [ ]; };
          };
        };
      };
      aspects = f.r.config.aspects;
      facts = genAspects.graphFacts f.cnf aspects;
      r =
        genAspects.instancesFor f.cnf aspects
          {
            suppliers = {
              ${src "t"}.thimble = "x";
              ${src "v1"}.bobbin = "v1";
              ${src "v2"}.bobbin = "v2";
            };
            containment = { };
          }
          (
            builtins.mapAttrs (_: v: {
              members = [ facts.nodeIdOf.main ];
              sources = {
                thimble = src "t";
              }
              // (if v == null then { } else { bobbin = src v; });
            }) names
          );
    in
    {
      inherit r;
      ids = builtins.mapAttrs (n: _: r.reaches.${n}.main) names;
      entries = builtins.mapAttrs (
        n: _: r.vertices.${builtins.head r.reaches.${n}.main}.entry
      ) names;
    };
  # what each reader's instance holds at `told`, where a module puts what it read
  seenWith =
    names: extra: modules:
    builtins.mapAttrs (
      _: e:
      let
        v = builtins.tryEval (builtins.deepSeq e.told e.told);
      in
      if v.success then v.value else "refused"
    ) (relationOf names extra (map (d: { aspects.main = d; }) modules)).entries;
  seen = seenWith readers;
  tells = f: [
    (
      { config, name, ... }:
      {
        told = mkIf (name == "main") (f config);
      }
    )
  ];
  foo = f: { config, ... }: { options.foo = list (f config); };
  sub = c: c.sub.low.chan or [ ];
  listed = c: builtins.concatMap (e: e.chan or [ ]) c.includes;
  value = { bobbin, ... }: { chan = [ bobbin ]; };
  key = { thimble, ... }: { sub.low = value; };
  element = { thimble, ... }: { includes = [ value ]; };
  off = { thimble, ... }: {
    foo = mkIf false [ "x" ];
    includes = [ value ];
  };
  # one place over hosts, hosts over users, in a closed world; what each host's instance of `aspect` holds at `told`
  placedIn =
    {
      hosts,
      users,
      env ? { },
      dye ? { },
      # by the user, a binding of his own under the key of that name
      keyed ? { },
      aspect ? "main",
      member ? aspect,
      readers ? hosts,
    }:
    modules: extra:
    let
      f = m.framework {
        inherit extra;
        inherit modules;
        cnf = {
          nodeKinds = [
            "spool"
            "thimble"
            "bobbin"
            "env"
            "dye"
            "k1"
            "k2"
            "k3"
            "k4"
            "k5"
            "k6"
          ];
          keySemantics = {
            nixos.category = "class";
            chan = {
              category = "channel";
              option = list { default = [ ]; };
            };
            told = {
              category = "channel";
              option = list { default = [ ]; };
            };
          };
        };
        closed = true;
      };
      aspects = f.r.config.aspects;
      facts = genAspects.graphFacts f.cnf aspects;
      entity = parent: kind: n: {
        name = n;
        value = {
          inherit parent;
          key = kind;
          identity = src n;
          marked = false;
          bindings =
            (if env ? ${n} then { env = src env.${n}; } else { }) // (if dye ? ${n} then { dye = src dye.${n}; } else { })
            // (if keyed ? ${n} then { ${keyed.${n}} = src keyed.${n}; } else { });
        };
      };
      r =
        genAspects.instancesFor f.cnf aspects
          {
            suppliers = builtins.listToAttrs (
              map (n: {
                name = src n;
                value = {
                  spool = n;
                  thimble = n;
                  bobbin = n;
                  env = n;
                  dye = n;
                  k1 = n;
                  k2 = n;
                  k3 = n;
                  k4 = n;
                  k5 = n;
                  k6 = n;
                };
              }) ([ "p" ] ++ hosts ++ users ++ builtins.attrValues env ++ builtins.attrValues dye ++ builtins.attrValues keyed)
            );
            containment = builtins.listToAttrs (
              [ (entity null "spool" "p") ] ++ map (entity "p" "thimble") hosts ++ map (entity "h1" "bobbin") users
            );
          }
          (
            builtins.listToAttrs (
              map (h: {
                name = h;
                value = {
                  members = [ facts.nodeIdOf.${member} ];
                  sources =
                    {
                      spool = src "p";
                      thimble = src (if builtins.elem h hosts then h else "h1");
                    }
                    // (if builtins.elem h hosts then { } else { bobbin = src h; })
                    // (if env ? ${h} then { env = src env.${h}; } else { })
                    // (if dye ? ${h} then { dye = src dye.${h}; } else { })
                    // (if keyed ? ${h} then { ${keyed.${h}} = src keyed.${h}; } else { });
                };
              }) readers
            )
          );
      told =
        h:
        let
          # wherever at the node: by the content's declaration
          at = builtins.filter (v: r.instantiates.${v} == [ aspect ]) (
            builtins.concatLists (builtins.attrValues r.reaches.${h})
            ++ builtins.concatMap (es: builtins.concatLists (builtins.attrValues es)) (
              builtins.attrValues r.arrives.${h}
            )
          );
          one = map (v: r.vertices.${v}.entry.told) (genPrelude.unique at);
          v = builtins.tryEval (builtins.deepSeq one one);
        in
        if v.success then builtins.concatLists v.value else "refused";
    in
    {
      inherit r;
      told = builtins.listToAttrs (
        map (h: {
          name = h;
          value = told h;
        }) readers
      );
    };
  placed = where: definition: extra: (placedIn where [ { aspects.main = definition; } ] extra).told;
  atHost = users: definition: extra: (placed { hosts = [ "h1" ]; inherit users; } definition extra).h1;
  twoHosts = placed {
    hosts = [
      "h1"
      "h2"
    ];
    users = [ ];
  };
  # a module that lists `what` at `main` where `f` says so
  lists = f: what: ({ config, name, ... }: { includes = mkIf (name == "main") (if f config then [ what ] else [ ]); });
  envOf = sub;
  # `main` has a part for an `env`, which the user alone has; `way` is his, and leads back to `main`
  ring =
    module:
    (placedIn {
      hosts = [ "h1" ];
      users = [ "v1" ];
      env.v1 = "e1";
    } [
      {
        aspects = {
          main = { thimble, ... }: { sub.low = { env, ... }: { chan = [ env ]; }; };
          way = { bobbin, env, ... }: { includes = [ "main" ]; };
        };
      }
    ] (tells envOf ++ [ module ])).told.h1;
  own = {
    one = [ "v1" ];
    two = [ "v2" ];
  };
in
{
  flake.tests.instance-reads = {
    test-each-reader-reads-its-own = {
      expr = {
        key = seen (tells sub) [ key ];
        beside = seen (tells sub) [
          key
          { sub.description = "s"; }
        ];
        default = seen ([ (foo (c: { default = sub c; })) ] ++ tells (c: c.foo)) [ key ];
        apply = seen (
          [
            (foo (c: {
              default = [ ];
              apply = x: x ++ sub c;
            }))
          ]
          ++ tells (c: c.foo)
        ) [ key ];
        defaultOfDefault = seen (
          [
            (foo (c: { default = c.bar; }))
            ({ config, ... }: { options.bar = list { default = sub config; }; })
          ]
          ++ tells (c: c.foo)
        ) [ key ];
        written = seen (
          [
            (foo (_: { default = [ ]; }))
            ({ config, ... }: { foo = mkDefault (sub config); })
          ]
          ++ tells (c: c.foo)
        ) [ key ];
        switchedOff = seen ([ (foo (c: { default = listed c; })) ] ++ tells (c: c.foo)) [ off ];
      };
      expected = {
        key = own;
        beside = own;
        default = own;
        apply = own;
        defaultOfDefault = own;
        written = own;
        switchedOff = own;
      };
    };
    # which reader sorts first decides nothing
    test-the-readers-names-decide-nothing = {
      expr = seenWith {
        one = "v2";
        two = "v1";
      } (tells sub) [ key ];
      expected = {
        one = [ "v2" ];
        two = [ "v1" ];
      };
    };
    # a finished function taken from another aspect, under a key of a function's result
    test-a-function-copied-under-a-key-is-read = {
      expr =
        builtins.mapAttrs (_: e: e.told)
          (relationOf readers (tells sub) [
            { aspects.other.sub.low = value; }
            (
              { config, ... }:
              {
                aspects.main =
                  { thimble, ... }:
                  {
                    sub.low = config.aspects.other.sub.low;
                  };
              }
            )
          ]).entries;
      expected = own;
    };
    # an aspect listed by value, whose own key is an inner function, or which is a function around one
    test-a-listed-aspects-part-is-read = {
      expr =
        let
          parts = c: builtins.concatMap (e: e.sub.chan or [ ]) c.includes;
          with' =
            extra: more: other:
            builtins.mapAttrs (_: e: e.told)
              (relationOf readers extra [
                { aspects.other = other; }
                ({ config, ... }: { aspects.main = { thimble, ... }: { includes = [ config.aspects.other ]; } // more; })
              ]).entries;
        in
        {
          key = with' (tells parts) { } { sub = value; };
          # a function itself has no address for a reader of the list; the default of a switched-off key reads it
          around = with' ([ (foo (c: { default = parts c; })) ] ++ tells (c: c.foo)) { foo = mkIf false [ "x" ]; } (
            { thimble, ... }: { sub = value; }
          );
        };
      expected = {
        key = own;
        around = own;
      };
    };
    # one that binds nothing for the inner function is refused by name, never handed a neighbour's value
    test-a-reader-without-the-argument-is-refused = {
      expr = seenWith (readers // { none = null; }) (tells sub) [ key ];
      expected = own // {
        none = "refused";
      };
    };
    # CONTROL: the outer instance stays shared where no module can write into it, or nothing inside reads more
    test-the-instance-is-shared-where-nobody-reads = {
      expr =
        let
          one = extra: d: let r = relationOf readers extra [ { aspects.main = d; } ]; in r.ids.one == r.ids.two;
        in
        {
          noModule = one [ ] key;
          flat = one (tells sub) ({ thimble, ... }: { sub.low.chan = [ thimble ]; });
          split = one (tells sub) key;
        };
      expected = {
        noModule = true;
        flat = true;
        split = false;
      };
    };
    # A guard written in a function's list is a part of its own, with a module as without one: it gets the module's content.
    test-a-guard-in-a-functions-list-is-a-part-beside-a-module = {
      expr =
        let
          parts =
            extra:
            let
              r =
                (relationOf readers extra [
                  {
                    aspects.main =
                      { thimble, ... }:
                      { includes = [ (genAspects.guard (genAspects.pred.has "bobbin") { description = "part"; }) ]; };
                  }
                ]).r;
            in
            builtins.length (builtins.attrNames r.vertices) - 1;
        in
        {
          noModule = parts [ ];
          module = parts (tells (_: [ "m" ]));
        };
      expected = {
        noModule = 2;
        module = 2;
      };
    };
    # A HOST does not bind what an inner function of its users takes. Where one user stands there, there is one value; where
    # two do, only what reads it is refused, and a module that does not look decides nothing.
    test-a-host-reads-what-its-one-user-gives = {
      expr = {
        one = atHost [ "v1" ] key (tells sub);
        two = atHost [ "v1" "v2" ] key (tells sub);
        twoUnread = atHost [ "v1" "v2" ] key (tells (_: [ "m" ]));
        nobody = atHost [ ] key (tells sub);
        # the part straight below the body, at a node nobody shares it with
        straight = atHost [ "v1" ] ({ thimble, ... }: { sub = value; }) (tells (c: c.sub.chan or [ ]));
        # a part that can do without the user stands at the host without it, also beside one that can't
        optional = atHost [ "v1" "v2" ] (
          { thimble, ... }: { sub.low = { bobbin ? "none", ... }: { chan = [ bobbin ]; }; }
        ) (tells sub);
        besideOne = atHost [ "v1" ] (
          { thimble, ... }:
          {
            sub.low = { bobbin ? "none", ... }: { chan = [ bobbin ]; };
            foo.low = value;
          }
        ) (tells (c: sub c ++ c.foo.low.chan or [ ]));
      };
      expected = {
        one = [ "v1" ];
        two = "refused";
        twoUnread = [ "m" ];
        nobody = [ ];
        straight = [ "v1" ];
        optional = [ "none" ];
        besideOne = [
          "none"
          "v1"
        ];
      };
    };
    # what is not cured: an unnamed element of the list, and `options`, have no reading beside a guard yet. Refused by name,
    # for every reader.
    test-elements-and-options-stay-refused = {
      expr = {
        elements = seen (tells listed) [ element ];
        options = seen [
          (
            { options, name, ... }:
            {
              told = mkIf (name == "main") (listed { includes = options.includes.value; });
            }
          )
        ] [ element ];
      };
      expected =
        let
          both = {
            one = "refused";
            two = "refused";
          };
        in
        {
          elements = both;
          options = both;
        };
    };
    # A host is given its one user's part, unnamed, and what an aspect module writes into it is content of it, as in nixpkgs.
    test-a-module-writes-into-a-hosts-part = {
      expr =
        let
          part = extra: at
            (placedIn {
              hosts = [ "h1" ];
              users = [ "v1" ];
            } [ { aspects.main = { thimble, ... }: { includes = [ ({ bobbin, ... }: { nixos.marker = "p-${bobbin}"; }) ]; }; } ] extra).r;
          at =
            r:
            let
              e = builtins.head r.vertices.${builtins.head r.reaches.h1.main}.entry.includes;
              v = builtins.tryEval (m.classMarker e.nixos);
            in
            if v.success then v.value else "refused";
        in
        {
          elsewhere = part [ ({ name, ... }: { nixos = mkIf (name == "zz") { marker = genMerge.mkForce "m"; }; }) ];
          there = part [ ({ name, ... }: { nixos = mkIf (name != "main") { marker = genMerge.mkForce "m"; }; }) ];
        };
      expected = {
        elsewhere = "p-v1";
        there = "m";
      };
    };
    # a part nobody reads is not opened: it may throw, or ask for what is not there
    test-an-unread-part-stays-closed = {
      expr =
        let
          with' = other: seen (tells sub) [ ({ thimble, ... }: { sub.low = value; } // other) ];
        in
        {
          throws = with' { odd = { bobbin, ... }: throw "not read"; };
          inside = with' { odd = { bobbin, ... }: { chan = throw "not read"; }; };
          missing = with' { odd = { bobbin, ... }: { chan = [ bobbin.nope ]; }; };
        };
      expected = {
        throws = own;
        inside = own;
        missing = own;
      };
    };
    # each reader's modules are folded for him alone: what one forces is nobody else's
    test-a-force-stays-with-its-reader = {
      expr = seen [
        (
          { config, name, ... }:
          {
            told = mkIf (name == "main") (
              genMerge.mkMerge [
                [ "both" ]
                (mkIf (sub config == [ "v1" ]) (genMerge.mkForce [ "forced" ]))
              ]
            );
          }
        )
      ] [ key ];
      expected = {
        one = [ "forced" ];
        two = [ "both" ];
      };
    };
    # What the instance takes for its parts is told to none of them. Host and user set an `env` each; `low` takes the host, its
    # part the user and `env`: the user's. RED before: with any module at all it was the host's. And `named`, listed beside
    # an inner function that takes `env`, was handed the user's.
    test-what-is-taken-for-a-part-is-told-to-no-other = {
      expr =
        let
          where = {
            hosts = [ "h1" ];
            users = [ "v1" ];
            env = {
              h1 = "e-host";
              v1 = "e-user";
            };
            member = "top";
          };
          says = { env, ... }: { chan = [ env ]; };
          tellsChan = [ ({ config, ... }: { told = config.chan; }) ];
          low = {
            aspects.top = { bobbin, ... }: { includes = [ "low" ]; };
            aspects.low = { thimble, ... }: { sub = { bobbin, env, ... }: { chan = [ env ]; }; };
          };
          named = {
            aspects.top = { bobbin, ... }: { includes = [ ({ env, ... }: { description = "e"; }) "named" ]; };
            aspects.named = says;
          };
        in
        {
          part = (placedIn (where // { aspect = "low"; }) [ low ] [ ({ config, name, ... }: { told = mkIf (name == "low") (config.sub.chan or [ ]); }) ]).told.h1;
          beside = (placedIn (where // { aspect = "named"; }) [ named ] tellsChan).told.h1;
        };
      expected = {
        part = [ "e-user" ];
        beside = [ "e-host" ];
      };
    };
    # An aspect listed by name holds a function of the user, and a module writes into every aspect. The function is one, so it has the module's
    # part. RED where a function in a plain list says nothing of what it holds of an aspect: refused, or served without that part.
    test-a-named-aspects-part-has-what-a-module-writes = {
      expr =
        let
          parts =
            extra:
            let
              r = (relationOf readers extra [ { aspects.main = { thimble, ... }: { includes = [ "oth" ]; }; aspects.oth.includes = [ value ]; } ]).r;
            in
            map (v: r.vertices.${v}.entry.told or null) (
              builtins.filter (v: r.instantiates.${v} != [ "main" ]) (builtins.attrNames r.vertices)
            );
        in
        {
          noModule = parts [ ];
          module = parts [ { told = [ "m" ]; } ];
          # one that reads what `oth` lists would find the function there, not what it gives
          readsIt = parts [ ({ config, ... }: { told = listed config; }) ];
        };
      expected = {
        noModule = [
          null
          null
        ];
        module = [
          [ "m" ]
          [ "m" ]
        ];
        readsIt = [ ];
      };
    };
    # WHO STANDS WHERE CAN CHANGE WITH AN ANSWER, more than once. `one` listed for `v2` alone has nobody for its part, which is for
    # `v1`; the host lists the next one only once the one before is answered. RED with exactly two walks: `z3` says nobody.
    # `back`: the last answer brings `g` through `v2` too, so what `v1` alone had given is no longer the one value.
    test-answers-that-list-the-next-aspect = {
      expr =
        let
          for = v: x: { bobbin, ... }: { includes = if bobbin == v then [ x ] else [ ]; };
          z = builtins.genList (i: "z${toString i}") 4;
          chain =
            back:
            [
              {
                aspects = {
                  top.includes = [ (for "v1" "g") "z0" ] ++ map (for "v2") z;
                  g = { thimble, ... }: { sub = value; };
                  bring = for "v2" "g";
                  src.sub = genAspects.guard (genAspects.pred.all [
                    (genAspects.pred.has "bobbin")
                    (genAspects.pred.eq [ "bobbin" ] "v1")
                  ]) { chan = [ "v1" ]; };
                }
                // builtins.listToAttrs (
                  map (i: {
                    name = "after-z${toString i}";
                    value.includes = if i < 3 then [ "z${toString (i + 1)}" ] else if back then [ "bring" ] else [ ];
                  }) [ 0 1 2 3 ]
                );
              }
              (
                { config, ... }:
                {
                  aspects = builtins.listToAttrs (
                    map (name: {
                      inherit name;
                      value = { thimble, ... }: { sub = config.aspects.src.sub; };
                    }) z
                  );
                }
              )
            ];
          extra = [
            (
              { config, name, ... }:
              let
                v = config.sub.chan or [ ];
              in
              {
                told = mkIf (builtins.elem name (z ++ [ "g" ])) v;
                includes = mkIf (builtins.elem name z && v == [ "v1" ]) [ "after-${name}" ];
              }
            )
          ];
          at =
            back: aspect:
            (placedIn {
              hosts = [ "h1" ];
              users = [ "v1" "v2" ];
              member = "top";
              inherit aspect;
            } (chain back) extra).told.h1;
        in
        {
          last = at false "z3";
          kept = at false "g";
          back = at true "g";
        };
      expected = {
        last = [ "v1" ];
        kept = [ "v1" ];
        back = "refused";
      };
    };
    # two hosts below one place, an inner function over the whole context: each host its own (one id for both, and the
    # second is told the first one's)
    test-two-hosts-keep-their-own = {
      expr = twoHosts (
        { spool, ... }: { sub.low = args: { chan = [ args.thimble ]; }; }
      ) (tells sub);
      expected = {
        h1 = [ "h1" ];
        h2 = [ "h2" ];
      };
    };
    # a function beside a definition that switches a key off: that key is read off the body once more, fired by itself and
    # not from what the readers share. RED on a form that took the shared opening there: the whole evaluation stopped
    test-beside-a-switched-off-key-the-body-is-read-by-itself = {
      expr = seen ([ (foo (c: { default = sub c; })) ] ++ tells (c: c.foo)) [
        key
        { foo = mkIf false [ "x" ]; }
      ];
      expected = {
        one = [ "v1" ];
        two = [ "v2" ];
      };
    };
    # At the user's own node the part is fired in his instance, and it is an element of its list there: the content comes to it
    # as at the host. RED before: `p-v1`, without a word.
    test-a-module-writes-into-a-part-at-its-users-node = {
      expr =
        let
          at =
            reader:
            let
              r = (placedIn {
                hosts = [ "h1" ];
                users = [ "v1" ];
                readers = [
                  "h1"
                  "v1"
                ];
              } [ { aspects.main = { thimble, ... }: { includes = [ ({ bobbin, ... }: { nixos.marker = "p-${bobbin}"; }) ]; }; } ] [
                ({ name, ... }: { nixos = mkIf (name != "main") { marker = genMerge.mkForce "m"; }; })
              ]).r;
            in
            m.classMarker (builtins.head r.vertices.${builtins.head r.reaches.${reader}.main}.entry.includes).nixos;
        in
        {
          above = at "h1";
          own = at "v1";
        };
      expected = {
        above = "m";
        own = "m";
      };
    };
    # A value that only holds itself up. `first` lists what brings its value where it has one; nothing else brings it but `second`,
    # and only on the guess that `second` has none, which is wrong. Absent with the guess and without (ADR-0020). RED before: refused,
    # and before that `held` told `e1`.
    test-a-value-that-holds-itself-up-is-no-answer = {
      expr =
        let
          part = { thimble, ... }: { sub.low = { env, ... }: { chan = [ env ]; }; };
          to = a: { bobbin, env, ... }: { includes = [ a ]; };
          at =
            guess:
            (placedIn {
              hosts = [ "h1" ];
              users = [ "v1" ];
              env.v1 = "e1";
              aspect = "first";
              member = "top";
            } [
              {
                aspects = {
                  top.includes = [ "first" "second" "toSecond" ];
                  first = part;
                  second = part;
                  toSecond = to "second";
                  guessed = to "first";
                  itself = to "first";
                };
              }
            ] [
              (
                { config, name, ... }:
                {
                  told = mkIf (name == "first") (envOf config);
                  includes =
                    if name == "first" && envOf config != [ ] then
                      [ "itself" ]
                    else if name == "second" && guess && envOf config == [ ] then
                      [ "guessed" ]
                    else
                      [ ];
                }
              )
            ]).told.h1;
        in
        {
          held = at true;
          noGuess = at false;
        };
      expected = {
        held = [ ];
        noGuess = [ ];
      };
    };
    # One way with several givers. `main` hears v1 for certain; while it hears him alone it lists what gives each giver a value, and
    # each giver, without a value, lists v2's way to `main`. Two answers, however many givers there are. CONTROL: `main` lists nothing.
    # RED before for two and three: `e1 d2`.
    test-a-way-with-several-givers-is-no-way-out = {
      expr =
        let
          part = { thimble, ... }: { sub.low = { env, ... }: { chan = [ env ]; }; sub.high = { dye, ... }: { chan = [ dye ]; }; };
          hears = c: k: (c.sub.${k}.chan or [ ]) != [ ];
          at =
            back: givers:
            (placedIn {
              hosts = [ "h1" ];
              users = [
                "v1"
                "v2"
              ];
              env.v1 = "e1";
              dye.v2 = "d2";
              member = "top";
            } [
              {
                aspects = {
                  top.includes = [ "v1Main" ] ++ givers;
                  main = part;
                  v1Main = { bobbin, env, ... }: { includes = [ "main" ]; };
                  v2Main = { bobbin, dye, ... }: { includes = [ "main" ]; };
                }
                // genPrelude.genAttrs givers (_: part)
                // builtins.listToAttrs (
                  map (g: {
                    name = "v1-${g}";
                    value = { bobbin, env, ... }: { includes = [ g ]; };
                  }) givers
                );
              }
            ] [
              (
                { config, name, ... }:
                {
                  told = mkIf (name == "main") (config.sub.low.chan or [ ] ++ config.sub.high.chan or [ ]);
                  includes =
                    if name == "main" && back && hears config "low" && !(hears config "high") then
                      map (g: "v1-${g}") givers
                    else if builtins.elem name givers && !(hears config "low") then
                      [ "v2Main" ]
                    else
                      [ ];
                }
              )
            ]).told.h1;
        in
        {
          one = at true [ "ga" ];
          two = at true [ "ga" "gb" ];
          three = at true [ "ga" "gb" "gc" ];
          control = at false [ "ga" "gb" ];
        };
      expected = {
        one = "refused";
        two = "refused";
        three = "refused";
        control = [
          "e1"
          "d2"
        ];
      };
    };
    # A user's function written in place in another function's body: what it lists comes by that user's way, as it does under a name
    # (`named`), also where the body around it has parts (`beside`). Two hands on the way: `deep`. RED before: nobody was heard.
    test-what-a-part-written-in-place-lists-comes-by-its-user = {
      expr =
        let
          part = { thimble, ... }: { sub.low = { env, ... }: { chan = [ env ]; }; };
          his = { bobbin, env, ... }: { includes = [ "x" ]; };
          at =
            aspects:
            (placedIn {
              hosts = [ "h1" ];
              users = [ "v1" ];
              env.v1 = "e1";
              aspect = "x";
              member = "top";
            } [
              {
                aspects = {
                  top.includes = [ "around" ];
                  x = part;
                }
                // aspects;
              }
            ] [
              (
                { config, name, ... }:
                {
                  told = mkIf (name == "x") (envOf config);
                }
              )
            ]).told.h1;
        in
        {
          named = at {
            around = { thimble, ... }: { includes = [ "his" ]; };
            inherit his;
          };
          inPlace = at { around = { thimble, ... }: { includes = [ his ]; }; };
          beside = at { around = { thimble, ... }: part { inherit thimble; } // { includes = [ his ]; }; };
          deep = at {
            around = { thimble, ... }: { includes = [ ({ bobbin, env, ... }: { includes = [ { includes = [ "x" ]; } ]; }) ]; };
          };
        };
      expected = {
        named = [ "e1" ];
        inPlace = [ "e1" ];
        beside = [ "e1" ];
        deep = [ "e1" ];
      };
    };
    # Aspects with parts that list one another by the users they hear. `p0` brings the others, so not even the host's own way to them
    # is certain at first. "v1:p" is v1's function that lists `p`. What `p1` hears, or `refused`.
    # `lastGiver`: one answer, and one way has a second giver that is found last. RED before: THE WHOLE EVALUATION STOPPED, uncaught.
    # `beside`: another host, which has nothing to do with it, answers as well. RED before: it stopped too.
    # `twoUsers`: two answers, the same cause. RED before: one of them, silently. `threeUsers`: two answers, and what shows the second
    # one is a set of ways nobody had asked for when less was certain. RED before: one of them, silently.
    # `aloneOfFive`, `aloneOfEight`: `p2` lists otherwise while it hears v2 and nobody else. Two answers. RED before: one of them,
    # silently. `allButOne`: the same where it hears all eight but v2. Two answers.
    test-every-giver-and-every-set-counts = {
      expr =
        let
          part = { thimble, ... }: {
            sub.a = { env, ... }: { chan = [ "v1" ]; };
            sub.b = { dye, ... }: { chan = [ "v2" ]; };
            sub.c = { k1, ... }: { chan = [ "v3" ]; };
            sub.d = { k2, ... }: { chan = [ "v4" ]; };
            sub.e = { k3, ... }: { chan = [ "v5" ]; };
            sub.f = { k4, ... }: { chan = [ "v6" ]; };
            sub.g = { k5, ... }: { chan = [ "v7" ]; };
            sub.h = { k6, ... }: { chan = [ "v8" ]; };
          };
          heard = c: builtins.concatMap (k: c.sub.${k}.chan or [ ]) [ "a" "b" "c" "d" "e" "f" "g" "h" ];
          at = rules: (told rules [ "h1" ]).h1;
          told =
            rules: hosts:
            let
              ps = builtins.attrNames rules;
            in
            (placedIn {
              inherit hosts;
              users = [
                "v1"
                "v2"
                "v3"
                "v4"
                "v5"
                "v6"
                "v7"
                "v8"
              ];
              env.v1 = "e1";
              dye.v2 = "d2";
              keyed = {
                v3 = "k1";
                v4 = "k2";
                v5 = "k3";
                v6 = "k4";
                v7 = "k5";
                v8 = "k6";
              };
              aspect = "p1";
              member = "top";
            } [
              {
                aspects = {
                  top.includes = [ "p0" ];
                }
                // genPrelude.genAttrs ps (_: part)
                // builtins.listToAttrs (
                  builtins.concatMap (x: [
                    {
                      name = "v1:${x}";
                      value = { bobbin, env, ... }: { includes = [ x ]; };
                    }
                    {
                      name = "v2:${x}";
                      value = { bobbin, dye, ... }: { includes = [ x ]; };
                    }
                    {
                      name = "v3:${x}";
                      value = { bobbin, k1, ... }: { includes = [ x ]; };
                    }
                    {
                      name = "v4:${x}";
                      value = { bobbin, k2, ... }: { includes = [ x ]; };
                    }
                    {
                      name = "v5:${x}";
                      value = { bobbin, k3, ... }: { includes = [ x ]; };
                    }
                    {
                      name = "v6:${x}";
                      value = { bobbin, k4, ... }: { includes = [ x ]; };
                    }
                    {
                      name = "v7:${x}";
                      value = { bobbin, k5, ... }: { includes = [ x ]; };
                    }
                    {
                      name = "v8:${x}";
                      value = { bobbin, k6, ... }: { includes = [ x ]; };
                    }
                  ]) ps
                );
              }
            ] [
              (
                { config, name, ... }:
                {
                  told = mkIf (name == "p1") (heard config);
                  includes = if rules ? ${name} then rules.${name} (heard config) else [ ];
                }
              )
            ]).told;
          has = builtins.elem;
          stopped = {
            p0 = _: [ "p1" "v2:p1" ];
            p1 = h: if h == [ ] then [ "v1:p1" "v2:p2" ] else [ "v1:p2" ];
            p2 = h: if h == [ "v1" ] then [ "p1" ] else [ ];
          };
        in
        {
          lastGiver = at stopped;
          beside = (told stopped [ "h1" "h2" ]).h2;
          twoUsers = at {
            p0 = _: [ "p1" "v2:p1" "p2" ];
            p1 = h: if h == [ ] then [ "v1:p2" ] else [ "v1:p3" ];
            p2 = h: if has "v1" h then [ ] else [ "v2:p3" ];
            p3 = h: if h == [ "v1" ] then [ "v1:p2" ] else [ ];
          };
          aloneOfFive = at {
            p0 = _: [ "p1" "p2" ];
            p1 = h: if has "v3" h then [ ] else [ "v3:p2" ];
            p2 = h: [ "v2:p2" ] ++ (if h == [ "v2" ] then [ "v3:p1" ] else [ "v1:p2" "v4:p2" "v5:p2" ]);
          };
          aloneOfEight = at {
            p0 = _: [ "p1" "p2" ];
            p1 = h: if has "v3" h then [ ] else [ "v3:p2" ];
            p2 =
              h:
              [ "v2:p2" ]
              ++ (if h == [ "v2" ] then [ "v3:p1" ] else map (v: "${v}:p2") [ "v1" "v4" "v5" "v6" "v7" "v8" ]);
          };
          allButOne = at (
            let
              others = [ "v1" "v3" "v4" "v5" "v6" "v7" "v8" ];
            in
            {
              p0 = _: [ "p1" "p2" ];
              p1 = h: if has "v2" h then [ ] else [ "v2:p2" ];
              p2 = h: map (v: "${v}:p2") others ++ (if h == others then [ "v2:p1" ] else [ ]);
            }
          );
          threeUsers = at {
            p0 = _: [ "p1" "p2" ];
            p1 = h: if has "v3" h then [ ] else [ "v3:p2" ];
            p2 = h: [ "v2:p2" ] ++ (if h == [ "v2" ] then [ "v3:p1" ] else [ "v1:p2" ]);
          };
        };
      expected = {
        lastGiver = [
          "v1"
          "v2"
        ];
        beside = [ ];
        twoUsers = "refused";
        aloneOfFive = "refused";
        aloneOfEight = "refused";
        allButOne = "refused";
        threeUsers = "refused";
      };
    };
    # What stands for certain is no guess. `x` hears v1 through `v1X`, v2 through `v2X`.
    # `ensure`, `turned`: `x` asks for a provider where it has no value, and the provider, which has parts of its own, stands anyway
    # and always lists `v1X`. One answer. RED before: refused. `second`: the same with v2's provider, where v1 is certain. RED before.
    # `also`: two givers list `v2X` where they have no value, and `v1X`, which is certain anyway, always. Two answers. RED before: `e1 d2`.
    # `plain`: v2 comes through aspects without parts alone, so `x` never lacks him, and what it would list then was never possible,
    # though it would hold itself up. One answer.
    test-what-stands-for-certain-is-no-guess = {
      expr =
        let
          part = { thimble, ... }: { sub.low = { env, ... }: { chan = [ env ]; }; sub.high = { dye, ... }: { chan = [ dye ]; }; };
          lists = l: { thimble, ... }@args: part args // { includes = l; };
          hears = c: k: (c.sub.${k}.chan or [ ]) != [ ];
          v1 = a: { bobbin, env, ... }: { includes = [ a ]; };
          at =
            top: aspects: rules:
            (placedIn {
              hosts = [ "h1" ];
              users = [
                "v1"
                "v2"
              ];
              env.v1 = "e1";
              dye.v2 = "d2";
              aspect = "x";
              member = "top";
            } [
              {
                aspects = {
                  top.includes = top;
                  x = part;
                  v1X = v1 "x";
                  v2X = { bobbin, dye, ... }: { includes = [ "x" ]; };
                }
                // aspects;
              }
            ] [
              (
                { config, name, ... }:
                {
                  told = mkIf (name == "x") (config.sub.low.chan or [ ] ++ config.sub.high.chan or [ ]);
                  includes = if rules ? ${name} then rules.${name} (hears config "low") (hears config "high") else [ ];
                }
              )
            ]).told.h1;
          where = b: xs: if b then xs else [ ];
          ensure = top: at top { provider = lists [ "v1X" ]; } { x = low: _: where (!low) [ "provider" ]; };
          giver = low: _: [ "v1X" ] ++ where (!low) [ "v2X" ];
        in
        {
          ensure = ensure [
            "x"
            "provider"
          ];
          turned = ensure [
            "provider"
            "x"
          ];
          second = at [ "v1X" "provider" ] {
            provider = lists [ "v2X" ];
            v1Provider = v1 "provider";
          } { x = low: high: where (low && !high) [ "v1Provider" ]; };
          also = at [ "v1X" "ga" "gb" ] {
            ga = part;
            gb = part;
            v1Ga = v1 "ga";
            v1Gb = v1 "gb";
          } {
            x = low: high: where (low && !high) [
              "v1Ga"
              "v1Gb"
            ];
            ga = giver;
            gb = giver;
          };
          plain = at [ "v2X" "own" "x" ] {
            own = lists [ "own" ];
            v1Own = v1 "own";
          } { x = _: high: where (!high) [ "v1Own" ]; };
        };
      expected = {
        ensure = [ "e1" ];
        turned = [ "e1" ];
        second = [
          "e1"
          "d2"
        ];
        also = "refused";
        plain = [ "d2" ];
      };
    };
    # Four or five aspects each give `main` a way of its own, and `main` lists what leads back only while exactly two of them are
    # silent. Two answers. `other` is the second one: there `top` brings what `main` lists, and `main` then does list it, so it holds
    # together too. Of four every set is asked: refused. RED before: `e1 k1 k2 k3 k4`, one of the two, and nobody was told.
    # `ofFive` is A KNOWN FAULT, pinned as it is and NOT the wanted answer: it is one of the two; it should refuse. Seeing that means
    # asking for every combination.
    test-two-silent-of-four-refuse-and-of-five-are-not-seen = {
      expr =
        let
          four = [
            "k1"
            "k2"
            "k3"
            "k4"
          ];
          five = four ++ [ "dye" ];
          parts = {
            dye = { dye, ... }: { chan = [ dye ]; };
            low = { env, ... }: { chan = [ env ]; };
            k1 = { k1, ... }: { chan = [ k1 ]; };
            k2 = { k2, ... }: { chan = [ k2 ]; };
            k3 = { k3, ... }: { chan = [ k3 ]; };
            k4 = { k4, ... }: { chan = [ k4 ]; };
          };
          hears = c: k: (c.sub.${k}.chan or [ ]) != [ ];
          at =
            keys: more:
            (placedIn {
              hosts = [ "h1" ];
              users = [
                "v1"
                "w1"
                "w2"
                "w3"
                "w4"
                "w5"
              ];
              env.v1 = "e1";
              dye.w5 = "d5";
              keyed = {
                w1 = "k1";
                w2 = "k2";
                w3 = "k3";
                w4 = "k4";
              };
              member = "top";
            } [
              {
                aspects = {
                  top.includes = [ "v1Main" ] ++ map (k: "from-${k}") keys ++ more;
                  main = { thimble, ... }: { sub = parts; };
                  v1Main = { bobbin, env, ... }: { includes = [ "main" ]; };
                  v1From = { bobbin, env, ... }: { includes = [ "from-k1" "from-k2" ]; };
                  way-k1 = { bobbin, k1, ... }: { includes = [ "main" ]; };
                  way-k2 = { bobbin, k2, ... }: { includes = [ "main" ]; };
                  way-k3 = { bobbin, k3, ... }: { includes = [ "main" ]; };
                  way-k4 = { bobbin, k4, ... }: { includes = [ "main" ]; };
                  way-dye = { bobbin, dye, ... }: { includes = [ "main" ]; };
                }
                // builtins.listToAttrs (
                  map (k: {
                    name = "from-${k}";
                    value = { thimble, ... }: { sub.low = parts.low; };
                  }) keys
                );
              }
            ] [
              (
                { config, name, ... }:
                let
                  from = builtins.filter (k: name == "from-${k}") keys;
                in
                {
                  told = mkIf (name == "main") (builtins.concatMap (k: config.sub.${k}.chan or [ ]) ([ "low" ] ++ keys));
                  includes =
                    if from != [ ] then
                      (if hears config "low" then [ ] else [ "way-${builtins.head from}" ])
                    else if name == "main" && builtins.filter (k: !(hears config k)) keys == [ "k1" "k2" ] then
                      [ "v1From" ]
                    else
                      [ ];
                }
              )
            ]).told.h1;
        in
        {
          ofFour = at four [ ];
          other = at four [ "v1From" ];
          ofFive = at five [ ];
          otherOfFive = at five [ "v1From" ];
        };
      expected = {
        ofFour = "refused";
        other = [
          "e1"
          "k3"
          "k4"
        ];
        ofFive = [
          "e1"
          "k1"
          "k2"
          "k3"
          "k4"
          "d5"
        ];
        otherOfFive = [
          "e1"
          "k3"
          "k4"
          "d5"
        ];
      };
    };
    # Two aspects that each list, by the user they read, that user's way to the other, and nothing where they read none. What a third
    # one guessed and took back decided it: both absent, both `e1` or both `e2`. Each of the last two only holds itself up, so it is absent,
    # whatever was guessed (ADR-0020). RED before: refused with a guess. `cross`: each lists the other user's way, so one hears `e1` where
    # the other hears `e2`; the same.
    test-a-ring-by-user-is-not-decided-by-a-guess = {
      expr =
        let
          part = { thimble, ... }: { sub.low = { env, ... }: { chan = [ env ]; }; };
          to =
            who: a:
            { bobbin, env, ... }: { includes = if bobbin == who then [ a ] else [ ]; };
          at = by1: by2: guess:
            (placedIn {
              hosts = [ "h1" ];
              users = [
                "v1"
                "v2"
              ];
              env = {
                v1 = "e1";
                v2 = "e2";
              };
              aspect = "first";
              member = "top";
            } [
              {
                aspects = {
                  top.includes = [ "first" "second" "third" "fourth" "v1Fourth" ];
                  first = part;
                  second = part;
                  third = part;
                  v1First = to "v1" "first";
                  v2First = to "v2" "first";
                  v1Second = to "v1" "second";
                  v2Second = to "v2" "second";
                  v1Third = to "v1" "third";
                  # `third` gets its value some steps later, so its guess is acted on first
                  fourth = part;
                  v1Fourth = to "v1" "fourth";
                  step1 = { thimble, ... }: { includes = [ "step2" ]; };
                  step2 = { thimble, ... }: { includes = [ "step3" ]; };
                  step3 = { thimble, ... }: { includes = [ "v1Third" ]; };
                };
              }
            ] [
              (
                { config, name, ... }:
                let
                  reads = envOf config;
                  by = a: if reads == [ "e1" ] then [ "${by1}${a}" ] else if reads == [ "e2" ] then [ "${by2}${a}" ] else [ ];
                in
                {
                  told = mkIf (name == "first") reads;
                  includes =
                    if name == "first" then
                      by "Second"
                    else if name == "second" then
                      by "First"
                    else if name == "third" && reads == [ ] then
                      guess
                    else if name == "fourth" && reads != [ ] then
                      [ "step1" ]
                    else
                      [ ];
                }
              )
            ]).told.h1;
        in
        {
          none = at "v1" "v2" [ ];
          v1 = at "v1" "v2" [ "v1First" ];
          v2 = at "v1" "v2" [ "v2First" ];
          cross = map (at "v2" "v1") [
            [ ]
            [ "v1First" ]
            [ "v2First" ]
          ];
        };
      expected = {
        none = [ ];
        v1 = [ ];
        v2 = [ ];
        cross = [
          [ ]
          [ ]
          [ ]
        ];
      };
    };
    # A module that lists by WHICH user it reads. `second` hears v1 for certain, and v2 only where `first` has nothing; it lists what
    # gives `first` a value where it hears v1 alone. Two answers, though the first walk meets only one of them: refused. CONTROL
    # `noRing`: what it would list leads nowhere back.
    test-an-answer-nobody-tried-counts = {
      expr =
        let
          part = { thimble, ... }: { sub.low = { env, ... }: { chan = [ env ]; }; sub.high = { dye, ... }: { chan = [ dye ]; }; };
          by = what: a: if what == "env" then ({ bobbin, env, ... }: { includes = [ a ]; }) else ({ bobbin, dye, ... }: { includes = [ a ]; });
          hears = c: k: (c.sub.${k}.chan or [ ]) != [ ];
          at =
            back:
            (placedIn {
              hosts = [ "h1" ];
              users = [
                "v1"
                "v2"
              ];
              env.v1 = "e1";
              dye.v2 = "d2";
              aspect = "second";
              member = "top";
            } [
              {
                aspects = {
                  top.includes = [ "first" "v1Second" ];
                  first = part;
                  second = part;
                  other = part;
                  v2Second = by "dye" "second";
                  v1Second = by "env" "second";
                  v1First = by "env" "first";
                };
              }
            ] [
              (
                { config, name, ... }:
                {
                  told = mkIf (name == "second") (config.sub.low.chan or [ ] ++ config.sub.high.chan or [ ]);
                  includes =
                    if name == "first" && !(hears config "low") then
                      [ "v2Second" ]
                    else if name == "second" && hears config "low" && !(hears config "high") then
                      [ back ]
                    else
                      [ ];
                }
              )
            ]).told.h1;
        in
        {
          ring = at "v1First";
          noRing = at "other";
        };
      expected = {
        ring = "refused";
        noRing = [
          "e1"
          "d2"
        ];
      };
    };
    # A module that writes `includes` from a value two users give the host differently: the host has no one list, and refuses.
    # The refusal is that host's. Its users, and a host that has no users, are answered. RED before: `refused` for all four.
    test-a-hosts-refused-list-is-that-hosts = {
      expr =
        let
          p = placedIn {
            hosts = [
              "h1"
              "h2"
            ];
            users = [
              "v1"
              "v2"
            ];
            readers = [
              "h1"
              "h2"
              "v1"
              "v2"
            ];
          } [ { aspects = { main = key; extra.told = [ "x" ]; }; } ] (tells sub ++ [ (lists (c: sub c == [ "v1" ]) "extra") ]);
        in
        {
          inherit (p) told;
          refused = builtins.attrNames p.r.refused;
          # what it met stays in the relation, and refuses where it is read
          met = map (id: (builtins.tryEval (builtins.length p.r.vertices.${id}.entry.includes)).success) p.r.refused.h1;
        };
      expected = {
        told = {
          h1 = "refused";
          h2 = [ ];
          v1 = [ "v1" ];
          v2 = [ "v2" ];
        };
        refused = [ "h1" ];
        met = [ false ];
      };
    };
    # What a module lists may bring the very value it listed it for. An answer is given only where every way it rests on is
    # still there and every absence still holds. RED before: `whereAbsent` told `e1`, and `way`, which brings it, was gone.
    test-an-answer-rests-on-what-it-lists = {
      expr = {
        whereAbsent = ring (lists (c: envOf c == [ ]) "way");
        always = ring (lists (_: true) "way");
        wherePresent = ring (lists (c: envOf c != [ ]) "way");
      };
      expected = {
        whereAbsent = "refused";
        always = [ "e1" ];
        wherePresent = [ ];
      };
    };
    # A guess taken back. `first` has its value and lists nothing, `second` has none: one answer. Where each of two lists what brings
    # the other its value where its own is absent, there are two, also where the second is met only later (`ringLater`): refused, never
    # picked. `decided`: `top` brings `second` its value anyway, so the ring changes nothing, and there is one. `twoLater`: `third` stands
    # by v1's way, so what it lists does too, and `second` has its value for certain: one. RED before: refused.
    test-one-answer-or-none = {
      expr =
        let
          part = { thimble, ... }: { sub.low = { env, ... }: { chan = [ env ]; }; };
          to = a: { bobbin, env, ... }: { includes = [ a ]; };
          at =
            top: rules:
            (placedIn {
              hosts = [ "h1" ];
              users = [
                "v1"
                "v2"
              ];
              env.v1 = "e1";
              dye.v2 = "d2";
              aspect = "second";
              member = "top";
            } [
              {
                aspects = {
                  top.includes = top;
                  first = part;
                  second = part;
                  third = part;
                  toFirst = to "first";
                  toSecond = to "second";
                  toThird = to "third";
                  fourth = { thimble, ... }: { sub.low = { dye, ... }: { chan = [ dye ]; }; };
                  v2Fourth = { bobbin, dye, ... }: { includes = [ "fourth" ]; };
                };
              }
            ] ([
              (
                { config, name, ... }:
                {
                  told = mkIf (name == "second") (envOf config);
                  includes = if rules ? ${name} then rules.${name} (envOf config == [ ]) else [ ];
                }
              )
            ])).told.h1;
          where = b: x: if b then [ x ] else [ ];
        in
        {
          one = at [ "first" "second" "toFirst" ] { first = absent: where absent "toSecond"; };
          two = at [ "first" "second" ] {
            first = absent: where absent "toSecond";
            second = absent: where absent "toFirst";
          };
          twoLater = at [ "first" "third" "toThird" ] {
            first = absent: where absent "toSecond";
            second = absent: where absent "toFirst";
            third = absent: where (!absent) "second";
          };
          ringLater = at [ "first" "fourth" "v2Fourth" ] {
            first = absent: where absent "toSecond";
            second = absent: where absent "toFirst";
            fourth = absent: where (!absent) "second";
          };
          decided = at [ "first" "second" "toSecond" ] {
            first = absent: where absent "toSecond";
            second = absent: where absent "toFirst";
          };
        };
      expected = {
        one = [ ];
        two = "refused";
        twoLater = [ "e1" ];
        ringLater = "refused";
        decided = [ "e1" ];
      };
    };
    # What a module writes into every aspect is content of an unnamed part too, once, in the part's place; what adds nothing
    # is nothing. RED before: the class refused at the host, for `empty` as well, and with `list` the whole host.
    test-a-module-writes-into-every-part-of-a-host = {
      expr =
        let
          part =
            extra:
            let
              r = (placedIn {
                hosts = [ "h1" ];
                users = [ "v1" ];
              } [ { aspects = { main = { thimble, ... }: { includes = [ ({ bobbin, ... }: { chan = [ bobbin ]; }) ]; }; extra.told = [ "x" ]; }; } ] extra).r;
              v = builtins.tryEval (
                let
                  listed = builtins.head (builtins.filter builtins.isAttrs r.vertices.${builtins.head r.reaches.h1.main}.entry.includes);
                  # one that lists something is an instance of its own (`list`), beside the body that holds it
                  e =
                    if listed.__guard or false then
                      (builtins.head (builtins.filter (v: v.formals ? bobbin) (builtins.attrValues r.vertices))).entry
                    else
                      listed;
                in
                builtins.deepSeq (e.includes or [ ]) {
                  inherit (e) chan;
                  lists = builtins.length (e.includes or [ ]);
                  class = if e ? nixos && e.nixos != null then m.classMarker e.nixos else null;
                }
              );
            in
            if v.success then v.value else "refused";
        in
        {
          class = part [ (_: { nixos.marker = "m"; }) ];
          empty = (part [ (_: { nixos = { }; }) ]).chan;
          list = part [ ({ name, ... }: { includes = mkIf (name != "extra") [ "extra" ]; }) ];
          both = (part [ (_: { chan = [ "m" ]; }) ]).chan;
        };
      expected = {
        class = {
          chan = [ "v1" ];
          lists = 0;
          class = "m";
        };
        empty = [ "v1" ];
        list = {
          chan = [ "v1" ];
          lists = 1;
          class = null;
        };
        both = [
          "m"
          "v1"
        ];
      };
    };
    # A part whose whole body is switched off is no element, as in nixpkgs. RED before: one for both readers.
    test-a-part-switched-off-whole-is-not-counted = {
      expr = seen (tells (c: [ (toString (builtins.length c.includes)) ])) [
        ({ thimble, ... }: { includes = [ ({ bobbin, ... }: mkIf (bobbin == "v1") { chan = [ bobbin ]; }) ]; })
      ];
      expected = {
        one = [ "1" ];
        two = [ "0" ];
      };
    };
    # CONTROL: a caller that fires for its own context gets the whole body
    test-a-callers-own-firing-is-whole = {
      expr =
        let
          f = m.framework { modules = [ { aspects.main = { thimble, ... }: { includes = [ m.inner ({ bobbin, ... }: { description = "B-${bobbin}"; }) ]; }; } ]; };
        in
        map (e: e.description) (f.fire m.ctx f.r.config.aspects.main).includes;
      expected = [
        "T-x"
        "B-b"
      ];
    };
  };
}
