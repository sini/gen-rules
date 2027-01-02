# THE DECLARED TERMINAL SLOT. A rule contract's `terminals = [ { ctor; at; } ]` names the callback
# positions of its fired declarations; the door lowers each present one to a nested id at the slot,
# and the TERMINAL applies that id with its own `args`:
#
#   door { id; context; sources; args; }
#
# `args` is applied with Nix's own pattern semantics (the whole set; Den v1's
# `spec.instantiate (mkArgs spec)`), NOT the rule door's coordinate narrowing; where Nix would abort
# the application, the door refuses by name. A door built with `plan = { body; at; }` (the value the
# framework fires) serves a planned terminal from its own index; every other terminal is recovered
# positionally. The refusal MESSAGES are the error plane's (`ci/tests-error.nix`).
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
  f = import ./_fixtures/terminal.nix args;
  inherit (f)
    mk
    sInst
    sFin
    realize
    fnCount
    forces
    src
    noArgs
    ;
  R = genRules;
  T = genAlgebra.term genIdentity.hashIdentity;
  isRef = v: builtins.isAttrs v && v ? __bodyTerm && v ? id;
  codeOf = r: if r ? left then r.left.code else map (s: s.at) r.right;
  one =
    rules:
    mk {
      inherit rules;
      at = [ "x" ];
    };
  # both arms of the door: planned, and the same composition with no plan
  bothArms =
    c:
    map (planned: c planned) [
      true
      false
    ];

  # C17, the terminal calling convention: Den v1's own cases (`zz-cc.nix` against Den 32f3a2fa), the
  # same callbacks at the same argument shapes. v1 builds `{ pkgs; modules; }` when the spec carries
  # `pkgs` (4 modules) and `{ modules; }` otherwise (5: the 4 and a hostPlatform module).
  names = a: builtins.sort builtins.lessThan (builtins.attrNames a);
  withPkgs = {
    pkgs = "PKGS";
    modules = builtins.genList (_: { }) 4;
  };
  noPkgs.modules = builtins.genList (_: { }) 5;
  callbacks = {
    alias =
      a@{ modules, ... }:
      {
        names = names a;
      };
    ellipsis =
      { ... }@a:
      {
        names = names a;
      };
    open = a: { names = names a; };
    closedBoth =
      { modules, pkgs }:
      {
        inherit pkgs;
        nmods = builtins.length modules;
      };
    optional =
      {
        modules,
        pkgs ? "default",
        extra ? "x",
      }:
      {
        inherit pkgs extra;
      };
    optionalNoPkgs =
      {
        modules,
        pkgs ? "default",
      }:
      {
        inherit pkgs;
        nmods = builtins.length modules;
      };
    aliasNoPkgs =
      a@{ modules, ... }:
      {
        names = names a;
      };
    closedModulesOnly = { modules }: { n = builtins.length modules; };
    empty = { }: "none";
    reqMissing = { modules, host }: host;
  };
  argsOf =
    n:
    if
      builtins.elem n [
        "optionalNoPkgs"
        "aliasNoPkgs"
        "reqMissing"
      ]
    then
      noPkgs
    else
      withPkgs;
  convention =
    planned:
    let
      c = mk {
        inherit planned;
        at = [ "x" ];
        rules.p =
          { thimble, ... }:
          map (
            n:
            realize {
              name = n;
              instantiate = callbacks.${n};
            }
          ) (builtins.attrNames callbacks);
      };
    in
    builtins.mapAttrs (n: _: c.apply (c.at "x" n) (argsOf n)) callbacks;

  edgeRule.p =
    { thimble, ... }:
    [
      {
        ctor = "edge";
        target = "t-${thimble}";
      }
    ];
  edgeOnly = {
    emits = [
      "instantiate"
      "edge"
    ];
    rules = edgeRule;
  };
in
{
  flake.tests.terminal = {
    # C8b′: the slot list is normalised, so a repeated or reordered declaration lowers identically.
    test-terminal-slots-normalised = {
      expr =
        let
          a = R.terminalSlots {
            terminals = [
              sInst
              sInst
              sFin
            ];
          };
          b = R.terminalSlots {
            terminals = [
              sFin
              sInst
            ];
          };
        in
        {
          a = codeOf a;
          equal = a == b;
        };
      expected = {
        a = [
          [
            "target"
            "finalize"
          ]
          [
            "target"
            "instantiate"
          ]
        ];
        equal = true;
      };
    };

    # C8g: the slot grammar's refusals, by code; the same `at` under two ctors and an exact duplicate
    # are admitted. A firing under an overlapping contract is refused at the firing.
    test-terminal-slot-grammar-refusals = {
      expr =
        let
          slot = at: {
            ctor = "realize";
            inherit at;
          };
          code = ts: codeOf (R.terminalSlots { terminals = ts; });
          overlapping = mk {
            terminals = [
              (slot [ "target" ])
              sInst
            ];
            at = [ "x" ];
            rules.p = { thimble, ... }: [ (realize { instantiate = _: 1; }) ];
          };
          fired = overlapping.fire "x";
        in
        {
          overlap = code [
            (slot [ "target" ])
            sInst
          ];
          emptyPath = code [ (slot [ ]) ];
          intSegment = code [
            (slot [
              "target"
              0
            ])
          ];
          emptySegment = code [
            (slot [
              "target"
              ""
            ])
          ];
          unknownCtor = code [
            {
              ctor = "instantiate";
              inherit (sInst) at;
            }
          ];
          notAList = (R.terminalSlots { terminals = "x"; }).left.code;
          twoCtors = code [
            sInst
            {
              ctor = "edge";
              inherit (sInst) at;
            }
          ];
          exactDuplicate = code [
            sInst
            sInst
          ];
          firing = if builtins.isList fired then "fired" else fired.code;
        };
      expected = {
        overlap = "terminal-slots-overlap";
        emptyPath = "terminal-slot-malformed";
        intSegment = "terminal-slot-malformed";
        emptySegment = "terminal-slot-malformed";
        unknownCtor = "terminal-slot-malformed";
        notAList = "terminal-slots-malformed";
        twoCtors = [
          [
            "target"
            "instantiate"
          ]
          [
            "target"
            "instantiate"
          ]
        ];
        exactDuplicate = [
          [
            "target"
            "instantiate"
          ]
        ];
        firing = "policy-body/terminal-slots-overlap";
      };
    };

    # The slot is lowered only under the ctor that declares it: an `edge` with the same path keeps its
    # function, and the realised slot is a door reference with no function left in the target.
    test-terminal-slot-lowered-under-its-ctor-only = {
      expr =
        let
          c = mk {
            emits = [
              "instantiate"
              "edge"
            ];
            at = [ "x" ];
            rules.p =
              { thimble, ... }:
              [
                (realize {
                  name = "r";
                  instantiate = _: "real";
                })
                {
                  ctor = "edge";
                  target.instantiate = _: "edge-fn";
                }
              ];
          };
          fired = c.fire "x";
          edges = builtins.filter (d: d.ctor == "edge") fired;
        in
        {
          realizeIsRef = map (x: isRef x.d.target.instantiate) c.kept;
          realizeFunctions = map (x: fnCount x.d.target) c.kept;
          edgeKeepsFn = map (d: builtins.isFunction d.target.instantiate) edges;
        };
      expected = {
        realizeIsRef = [ true ];
        realizeFunctions = [ 0 ];
        edgeKeepsFn = [ true ];
      };
    };

    # Two slots on one declaration mint two ids, and the declaration order of the slots is immaterial.
    test-terminal-two-slots-order-immaterial = {
      expr =
        let
          rule.p =
            { thimble, ... }:
            [
              (realize {
                name = "d";
                instantiate = _: "i";
                finalize = _: "f";
              })
            ];
          shape =
            ts:
            map
              (x: {
                i = x.d.target.instantiate.id;
                f = x.d.target.finalize.id;
                ia =
                  (mk {
                    terminals = ts;
                    rules = rule;
                  }).apply
                    x
                    noArgs;
              })
              (mk {
                terminals = ts;
                rules = rule;
              }).kept;
          a = shape [
            sInst
            sInst
            sFin
          ];
          b = shape [
            sFin
            sInst
          ];
        in
        {
          equal = a == b;
          distinct = map (s: s.i != s.f) a;
          applied = map (s: s.ia) a;
        };
      expected = {
        equal = true;
        distinct = [
          true
          true
        ];
        applied = [
          "i"
          "i"
        ];
      };
    };

    # Presence is decided where the declaration is read: an absent slot path is left as written, and
    # a poisoned intermediate stays unforced at the firing.
    test-terminal-slot-presence-is-lazy = {
      expr =
        let
          deep = {
            ctor = "realize";
            at = [
              "target"
              "spec"
              "instantiate"
            ];
          };
          missing = mk {
            terminals = [ deep ];
            rules.p = { thimble, ... }: [ (realize { name = "m"; }) ];
          };
          poisoned = mk {
            terminals = [ deep ];
            rules.p =
              { thimble, ... }:
              [
                (realize {
                  name = "p";
                  spec = throw "poison";
                })
              ];
          };
          lazy = mk {
            rules.p =
              { thimble, ... }:
              [
                (realize {
                  name = "l1";
                  instantiate = throw "slot forced";
                })
                (realize {
                  name = "l2";
                  instantiate = _: throw "instantiator applied";
                })
              ];
          };
        in
        {
          missingUnchanged = map (x: x.d.target) missing.kept;
          poisonedNames = forces (map (x: x.d.target.name) poisoned.kept);
          poisonedStillPoison = forces (map (x: x.d.target.spec) poisoned.kept);
          lazyNames = map (x: x.d.target.name) lazy.kept;
        };
      expected = {
        missingUnchanged = [
          { name = "m"; }
          { name = "m"; }
        ];
        poisonedNames = true;
        poisonedStillPoison = false;
        lazyNames = [
          "l1"
          "l2"
          "l1"
          "l2"
        ];
      };
    };

    # A term already at the slot is lowered like any value (the terminal refuses it as not callable);
    # data and terms elsewhere in the target are untouched.
    test-terminal-slot-term-and-data = {
      expr =
        let
          c = one {
            p =
              { thimble, ... }:
              [
                (realize {
                  name = "t";
                  instantiate = T.term.ref "a-term";
                  data = {
                    body = 1;
                    plain = "x";
                  };
                  aterm = T.term.ref "kept";
                })
              ];
          };
          x = c.at "x" "t";
        in
        {
          atSlot = c.apply x noArgs;
          data = x.d.target.data;
          aterm = x.d.target.aterm.id;
        };
      expected = {
        atSlot.refused = "terminal-not-callable";
        data = {
          body = 1;
          plain = "x";
        };
        aterm = "kept";
      };
    };

    # A slot in a nested closure's output, and two thimbles from two sources: each terminal answers
    # at its own coordinate, under either arm; at the other thimble's source it is `source-rebound`.
    test-terminal-nested-and-per-source = {
      expr = bothArms (
        planned:
        let
          nested = mk {
            inherit planned;
            rules.p =
              { thimble, ... }:
              [
                (
                  { thimble, ... }:
                  [
                    (realize {
                      name = "n";
                      instantiate = _: { nested = thimble; };
                    })
                  ]
                )
              ];
          };
          two = mk {
            inherit planned;
            rules.p =
              { thimble, ... }:
              [
                (realize {
                  name = "c";
                  instantiate = _: { captured = thimble; };
                })
              ];
          };
          other = t: if t == "x" then "y" else "x";
        in
        {
          nested = map (x: nested.apply x noArgs) nested.kept;
          captured = map (x: two.apply x noArgs) two.kept;
          distinctIds = builtins.length (
            builtins.attrNames (
              builtins.listToAttrs (
                map (x: {
                  name = x.d.target.instantiate.id;
                  value = null;
                }) two.kept
              )
            )
          );
          swapped = map (x: (two.terminalAt x (other x.t) noArgs).left.code or "right") two.kept;
        }
      );
      expected =
        let
          arm = {
            nested = [
              { nested = "x"; }
              { nested = "y"; }
            ];
            captured = [
              { captured = "x"; }
              { captured = "y"; }
            ];
            distinctIds = 2;
            swapped = [
              "source-rebound"
              "source-rebound"
            ];
          };
        in
        [
          arm
          arm
        ];
    };

    # Two rules realising one name: each terminal answers with its own rule's callback; a
    # non-callable slot and an open callback, both arms.
    test-terminal-per-rule-and-refusals = {
      expr = bothArms (
        planned:
        let
          c = mk {
            inherit planned;
            at = [ "x" ];
            rules = {
              a = { thimble, ... }: [
                (realize {
                  name = "s";
                  instantiate = _: "fromA";
                })
              ];
              b = { thimble, ... }: [
                (realize {
                  name = "s";
                  instantiate = _: "fromB";
                })
              ];
              nc = { thimble, ... }: [
                (realize {
                  name = "nc";
                  instantiate = "not a function";
                })
              ];
              cu = { thimble, ... }: [
                (realize {
                  name = "cu";
                  instantiate = a: builtins.attrNames a;
                })
              ];
            };
          };
          by = n: map (x: c.apply x noArgs) (builtins.filter (x: x.d.target.name == n) c.kept);
        in
        {
          repeats = by "s";
          nonCallable = by "nc";
          customArgs = by "cu";
        }
      );
      expected =
        let
          arm = {
            repeats = [
              "fromA"
              "fromB"
            ];
            nonCallable = [ { refused = "terminal-not-callable"; } ];
            customArgs = [ [ "modules" ] ];
          };
        in
        [
          arm
          arm
        ];
    };

    # C17: Den v1's terminal calling convention, measured against Den 32f3a2fa (spec v4 §3a). The
    # seven successful cases are v1's values; the three that abort in v1 are named refusals. Both arms.
    test-terminal-calling-convention-is-den-v1s = {
      expr = bothArms convention;
      expected =
        let
          both.names = [
            "modules"
            "pkgs"
          ];
          arm = {
            alias = both;
            ellipsis = both;
            open = both;
            closedBoth = {
              pkgs = "PKGS";
              nmods = 4;
            };
            optional = {
              pkgs = "PKGS";
              extra = "x";
            };
            optionalNoPkgs = {
              pkgs = "default";
              nmods = 5;
            };
            aliasNoPkgs.names = [ "modules" ];
            closedModulesOnly.refused = "terminal-args-unexpected";
            empty.refused = "terminal-args-unexpected";
            reqMissing.refused = "required-coordinate-absent";
          };
        in
        [
          arm
          arm
        ];
    };

    # `args` belongs to the terminal: a slot id applied without it, and `args` given to an id that
    # names no slot, are refused by name.
    test-terminal-args-belong-to-the-terminal = {
      expr = bothArms (
        planned:
        let
          c = mk {
            inherit planned;
            at = [ "x" ];
            rules.p =
              { thimble, ... }:
              [
                (realize {
                  name = "a";
                  instantiate = _: 1;
                })
              ];
          };
          x = c.at "x" "a";
          rootId = c.cfg.rules.p.body.id;
        in
        {
          noArgs =
            (c.door {
              id = x.d.target.instantiate.id;
              context.thimble = "x";
              sources.thimble = src "x";
            }).left.code;
          argsAtRoot =
            (c.door {
              id = rootId;
              context.thimble = "x";
              sources.thimble = src "x";
              args = noArgs;
            }).left.code or "right";
        }
      );
      expected = [
        {
          noArgs = "terminal-args-absent";
          argsAtRoot = "not-a-terminal-slot";
        }
        {
          noArgs = "terminal-args-absent";
          argsAtRoot = "not-a-terminal-slot";
        }
      ];
    };

    # A planned firing forces no more of its context than the unplanned door: a formal the closure names
    # but never reads is never forced, so a poisoned unread coordinate fires on both arms. Rows are keyed
    # by received sources alone, under the framework's obligation that equal sources carry equal context.
    test-terminal-planned-firing-leaves-an-unread-formal-unforced = {
      expr = bothArms (
        planned:
        let
          ctx = {
            thimble = "x";
            spool = throw "UNREAD-CONTEXT";
          };
          c = mk {
            inherit planned;
            at = [ ];
            extraRows = [
              {
                context = ctx;
                sources.thimble = src "x";
              }
            ];
            rules.p =
              { thimble, spool, ... }:
              [
                (realize {
                  name = "n";
                  instantiate = _: thimble;
                })
              ];
          };
          fired = c.fireRow {
            context = ctx;
            sources.thimble = src "x";
          };
          t = builtins.tryEval (
            builtins.deepSeq (map (d: d.target.name) fired) (map (d: d.target.name) fired)
          );
        in
        if t.success then t.value else "threw"
      );
      expected = [
        [ "n" ]
        [ "n" ]
      ];
    };

    # C10: the terminal and the root firing read only their RECEIVED sources: an unread poisoned
    # coordinate is never forced; swapped, missing and raw sources are refused by name.
    test-terminal-source-cases = {
      expr =
        let
          c = mk {
            at = [ "x" ];
            rules.p =
              { thimble, ... }:
              [
                (realize {
                  name = "c";
                  instantiate = _: { captured = thimble; };
                })
              ];
          };
          x = c.at "x" "c";
          tryV =
            v:
            let
              t = builtins.tryEval (builtins.deepSeq v v);
            in
            if t.success then t.value else "THREW";
        in
        {
          ok = c.applyWith x { thimble = src "x"; } noArgs;
          swapped = c.applyWith x { thimble = src "y"; } noArgs;
          extraneousPoison = tryV (
            c.applyWith x {
              thimble = src "x";
              bobbin = throw "UNREAD";
            } noArgs
          );
          missing = c.applyWith x { } noArgs;
          raw = c.applyWith x { thimble = "thimble:x"; } noArgs;
          rootUnreadPoison = tryV (
            builtins.length (
              c.fireRow {
                context.thimble = "x";
                sources = {
                  thimble = src "x";
                  bobbin = throw "UNREAD";
                };
              }
            )
          );
        };
      expected = {
        ok.captured = "x";
        swapped.refused = "source-rebound";
        extraneousPoison.captured = "x";
        missing.refused = "source-rebound";
        raw.refused = "source-rebound";
        rootUnreadPoison = 1;
      };
    };

    # den-hoag-ojne0: sources outside refId's domain are refused BY NAME where a nested id would be
    # minted from them, never an abort; a firing that mints none still fires.
    test-terminal-invalid-source-is-named = {
      expr =
        let
          raw = t: "thimble:${t}";
          fired =
            c:
            map
              (
                t:
                let
                  r = c.fire t;
                in
                if builtins.isList r then "fired" else r.code
              )
              [
                "x"
                "y"
              ];
        in
        {
          slot = fired (mk {
            sourceOf = raw;
            rules.p = { thimble, ... }: [ (realize { instantiate = _: 1; }) ];
          });
          nested = fired (mk {
            sourceOf = raw;
            rules.p = { thimble, ... }: [ ({ thimble, ... }: [ (realize { }) ]) ];
          });
          plain = fired (mk (edgeOnly // { sourceOf = raw; }));
          minted = fired (mk {
            rules.p = { thimble, ... }: [ (realize { instantiate = _: 1; }) ];
          });
        };
      expected = {
        slot = [
          "policy-body/source-identity-malformed"
          "policy-body/source-identity-malformed"
        ];
        nested = [
          "policy-body/source-identity-malformed"
          "policy-body/source-identity-malformed"
        ];
        plain = [
          "fired"
          "fired"
        ];
        minted = [
          "fired"
          "fired"
        ];
      };
    };

    # C12: an unrelated plan row whose sources throw never decides another row's firing.
    test-terminal-plan-locality = {
      expr =
        let
          c = mk (
            edgeOnly
            // {
              at = [ "x" ];
              extraRows = [
                {
                  context.thimble = "poison";
                  sources.thimble = throw "UNRELATED-ROW";
                }
              ];
            }
          );
        in
        map (d: removeAttrs d [ "__mint" ]) (c.fire "x");
      expected = map (d: removeAttrs d [ "__mint" ]) [
        {
          ctor = "edge";
          target = "t-x";
        }
      ];
    };

    # C18's semantic half: a root declaring no slots fires the same output on a planned door holding
    # never-fired rows as on the door with no plan.
    test-terminal-slotless-root-unchanged-by-the-plan = {
      expr = map (map (d: removeAttrs d [ "__mint" ])) (
        bothArms (
          planned:
          (mk (
            edgeOnly
            // {
              inherit planned;
              terminals = [ ];
              at = [ "x" ];
              extraRows = map (i: (mk edgeOnly).rowOf "inert-${toString i}") (builtins.genList (i: i) 8);
            }
          )).fire
            "x"
        )
      );
      expected =
        let
          out = map (d: removeAttrs d [ "__mint" ]) [
            {
              ctor = "edge";
              target = "t-x";
            }
          ];
        in
        [
          out
          out
        ];
    };

    # C13: the planned index is door-private: every fired list is first-order and serialisable, and
    # the terminals still resolve.
    test-terminal-sidecar-private = {
      expr =
        let
          c = mk {
            rules.p =
              { thimble, ... }:
              [
                (realize {
                  name = "w";
                  instantiate = _: thimble;
                  extra = "d";
                })
              ];
          };
          outs = map c.fire f.thimbles;
        in
        {
          functions = fnCount outs;
          serialises = builtins.isString (builtins.toJSON outs);
          terminals = map (x: c.apply x noArgs) c.kept;
        };
      expected = {
        functions = 0;
        serialises = true;
        terminals = [
          "x"
          "y"
        ];
      };
    };

    # C14: the index is per door: two compositions minting the same ids answer with their own content.
    test-terminal-freshness = {
      expr =
        let
          comp =
            v:
            mk {
              rules.p =
                { thimble, ... }:
                [
                  (realize {
                    name = "f";
                    instantiate = _: v;
                  })
                ];
            };
          a = comp "old";
          b = comp "new";
        in
        {
          a = map (x: a.apply x noArgs) a.kept;
          b = map (x: b.apply x noArgs) b.kept;
          sameIds = map (x: x.d.target.instantiate.id) a.kept == map (x: x.d.target.instantiate.id) b.kept;
        };
      expected = {
        a = [
          "old"
          "old"
        ];
        b = [
          "new"
          "new"
        ];
        sameIds = true;
      };
    };

    # C11's semantic half: a multi-thimble plan with a captured, a nested, a partial and a
    # never-firing rule, and one ad-hoc thimble outside the plan: every terminal answers at its own
    # thimble, none refused.
    test-terminal-multi-plan = {
      expr =
        let
          k = 3;
          c = mk {
            at = [
              "x"
              "y"
              "z"
            ];
            unplanned = [ "w" ];
            rules = {
              cap =
                { thimble, ... }:
                builtins.genList (
                  j:
                  realize {
                    name = "cap-${toString j}";
                    instantiate = _: { captured = thimble; };
                  }
                ) k;
              nest =
                { thimble, ... }:
                [
                  (
                    { thimble, ... }:
                    builtins.genList (
                      j:
                      realize {
                        name = "nest-${toString j}";
                        instantiate = _: { captured = thimble; };
                      }
                    ) k
                  )
                ];
              off =
                { thimble, ... }:
                if thimble == "x" then
                  [
                    (realize {
                      name = "off";
                      instantiate = _: { captured = thimble; };
                    })
                  ]
                else
                  [ ];
              cond = { thimble, spool, ... }: [ (realize { instantiate = _: { captured = spool; }; }) ];
            };
          };
          vs = map (x: {
            inherit (x) t;
            v = c.apply x noArgs;
          }) c.kept;
        in
        {
          terminals = builtins.length vs;
          byThimble = builtins.mapAttrs (_: builtins.length) (builtins.groupBy (x: x.t) vs);
          wrong = builtins.filter (x: (x.v.captured or null) != x.t) vs;
        };
      expected = {
        terminals = 25;
        byThimble = {
          w = 6;
          x = 7;
          y = 6;
          z = 6;
        };
        wrong = [ ];
      };
    };
  };
}
