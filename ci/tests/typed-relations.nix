# Tests for `genRules.typedRelationalProgram` and `kindRelation` / `refRelation` / `revRelation`:
#   - Schema-driven references from `kind.refs` (no `refSpecs`)
#   - Opaque tagged relation constructors (no parsed strings)
#   - `gen-select` selector predicates (`adapters.registry.mkContext` + `matches`)
#   - Refusal cells (`C`, `C2`, `F`, unbound select/guard vars, missing metadata, undeclared guard field)
#   - Lazy entity payload (`throw` on unread field succeeds)
#   - Zero forcing of `gen-select` for callers not using `typedRelationalProgram`
{
  genRules,
  genAlgebra,
  genIdentity,
  genAspects,
  genProgram,
  genMerge,
  genPrelude,
  genSelect,
  ...
}:
let
  V = v: { var = v; };
  L = rel: args: {
    inherit rel;
    args = map V args;
  };
  refused = expr: !(builtins.tryEval (builtins.deepSeq expr expr)).success;
  tv =
    m: a:
    let
      r = m.resolve a;
    in
    if r.flag == "U" then
      "U"
    else if r.included then
      "T"
    else
      "F";

  # Mint real schema-marked kind values (as `gen-schema` stamps `__mint.minted` + `__kindSelf`).
  mkKind =
    name: extra:
    let
      m = genIdentity.hashIdentity "schema-kind" [ "kind" ] (_: name);
      self = {
        kind = name;
        refs = extra.refs or { };
        options = extra.options or { };
        __sealed = { };
        __mint = {
          minted = m;
        };
        __kindSelf = _: self;
        __kindAncestors = { };
      };
    in
    self;

  kindS = mkKind "s" {
    refs = {
      n = {
        refKind = "s";
      };
      h = {
        refKind = "h";
      };
    };
    options = {
      env = { };
      want = { };
      tag = { };
      bad = { };
    };
  };
  kindH = mkKind "h" { };

  ent = id: a: { id_hash = id; } // a;

  kindSRel = genRules.kindRelation kindS;
  kindHRel = genRules.kindRelation kindH;
  refSN = genRules.refRelation kindS "n";
  revSN = genRules.revRelation kindS "n";

  regsS = {
    s = {
      kind = kindS;
      entries = {
        a = ent "s0" {
          n = regsS.s.entries.b;
          h = null;
          env = null;
          want = "prod";
          tag = "web";
        };
        b = ent "s1" {
          n = null;
          h = null;
          env = "prod";
          want = "prod";
          tag = "db";
        };
      };
    };
  };
in
{
  flake.tests.typed-relations = {
    # C_rule_heads_an_input: rule heading a `kindRelation` is refused
    test-C-rule-heads-an-input-refused = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS // {
            h = {
              kind = kindH;
              entries = { };
            };
          };
          relations = {
            bad = [ "s" ];
          };
          rules = [
            {
              name = "k";
              head = L kindHRel [ "x" ];
              pos = [ (L kindSRel [ "x" ]) ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # C2_same_kind_head_unseen: rule heading a `refRelation` (even with `n = null`) is refused
    test-C2-same-kind-head-unseen-refused = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = {
            s = {
              kind = kindS;
              entries = {
                a = ent "s0" { n = null; };
                b = ent "s1" { n = null; };
              };
            };
          };
          relations = {
            bad = [ "s" ];
          };
          rules = [
            {
              name = "k";
              head = L refSN [
                "x"
                "x"
              ];
              pos = [ (L kindSRel [ "x" ]) ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # D_idb_shadows_input_signature: string relation `"kind:s"` cannot collide with tagged `kindRelation`
    test-D-idb-disjoint-from-tagged-input = {
      expr =
        let
          res = genRules.typedRelationalProgram {
            registries = regsS;
            relations = {
              "kind:s" = [ "s" ];
            };
            rules = [
              {
                name = "copy";
                head = L "kind:s" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        tv res.model (res.atom "kind:s" [ "s0" ]);
      expected = "T";
    };

    # F_missing_metadata: missing `kind` metadata on empty registry is refused
    test-F-missing-metadata-refused = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = {
            s = {
              kind = {
                kind = "s";
              };
              entries = { };
            };
          };
          relations = {
            r = [ "s" ];
          };
          rules = [ ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # F_control_metadata: valid metadata on empty registry succeeds with 0 declarations
    test-F-control-metadata = {
      expr =
        let
          res = genRules.typedRelationalProgram {
            registries = {
              s = {
                kind = kindS;
                entries = { };
              };
              h = {
                kind = kindH;
                entries = { };
              };
            };
            relations = {
              r = [ "s" ];
            };
            rules = [
              {
                name = "r";
                head = L "r" [ "x" ];
                pos = [
                  (L (genRules.refRelation kindS "h") [
                    "x"
                    "y"
                  ])
                ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        builtins.length res.declarations;
      expected = 0;
    };

    # L_null_guard: `null != "prod"` evaluates to `false` (absent field never matches/mismatches)
    test-L-null-guard = {
      expr =
        let
          res = genRules.typedRelationalProgram {
            registries = {
              s = {
                kind = kindS;
                entries = {
                  a = ent "s0" {
                    env = null;
                    want = "prod";
                  };
                };
              };
            };
            relations = {
              bad = [ "s" ];
            };
            rules = [
              {
                name = "bad";
                head = L "bad" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "env";
                    };
                    op = "!=";
                    right = {
                      var = "x";
                      field = "want";
                    };
                  }
                ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        tv res.model (res.atom "bad" [ "s0" ]);
      expected = "F";
    };

    # Lazy entity payload: unread throwing field is never forced
    test-lazy-entity-payload-not-forced = {
      expr =
        let
          res = genRules.typedRelationalProgram {
            registries = {
              s = {
                kind = kindS;
                entries = {
                  a = ent "s0" {
                    bad = throw "unread payload MUST NOT be forced";
                  };
                };
              };
            };
            relations = {
              seen = [ "s" ];
            };
            rules = [
              {
                name = "seen";
                head = L "seen" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        tv res.model (res.atom "seen" [ "s0" ]);
      expected = "T";
    };

    # Schema-driven ref + rev + gen-select selector + aggregate in one call
    test-ref-rev-select-and-aggregate = {
      expr =
        let
          res = genRules.typedRelationalProgram {
            registries = regsS;
            relations = {
              reached = [ "s" ];
            };
            rules = [
              {
                name = "r";
                head = L "reached" [ "y" ];
                pos = [
                  (L refSN [
                    "x"
                    "y"
                  ])
                  (L revSN [
                    "y"
                    "x"
                  ])
                ];
                selects = [
                  {
                    var = "x";
                    selector = genSelect.kind kindS;
                  }
                ];
              }
            ];
            complete = true;
            prior = null;
            aggregate = {
              groups = [ "g" ];
              tuples = [
                {
                  group = "g";
                  member = "s0";
                  rel = "reached";
                  args = [ "s0" ];
                  value = 1;
                }
                {
                  group = "g";
                  member = "s1";
                  rel = "reached";
                  args = [ "s1" ];
                  value = 2;
                }
              ];
              comparison = {
                measure = "sum";
                op = ">=";
                bound = 2;
              };
            };
          };
        in
        {
          s0 = tv res.model (res.atom "reached" [ "s0" ]);
          s1 = tv res.model (res.atom "reached" [ "s1" ]);
          sum = res.aggregate.groups.g.sum;
          decision = res.aggregate.groups.g.decision;
        };
      expected = {
        s0 = "F";
        s1 = "T";
        sum = 2;
        decision = "true";
      };
    };

    # Zero-forcing for non-users: `select = throw "..."` does not affect existing gen-rules exports
    test-gen-select-not-forced-when-unused = {
      expr =
        let
          gr = import ../../lib {
            algebra = genAlgebra;
            identity = genIdentity;
            aspects = genAspects;
            program = genProgram;
            merge = genMerge;
            prelude = genPrelude;
            select = throw "gen-select MUST NOT be forced by non-users";
          };
          ab = gr.abnormality {
            head = "ab";
            when = (genAlgebra.term genIdentity.hashIdentity).term.always;
            relata = [ ];
          };
        in
        (builtins.head ab).head;
      expected = "ab";
    };

    # Binary guard `x != y` over `ref(x, y)` filters self-loops without Cartesian product
    test-binary-guard-over-ref = {
      expr =
        let
          regsLoop = {
            s = {
              kind = kindS;
              entries = {
                a = ent "s0" { n = regsLoop.s.entries.b; };
                b = ent "s1" { n = regsLoop.s.entries.b; };
              };
            };
          };
          res = genRules.typedRelationalProgram {
            registries = regsLoop;
            relations = {
              e = [
                "s"
                "s"
              ];
            };
            rules = [
              {
                name = "e";
                head = L "e" [
                  "x"
                  "y"
                ];
                pos = [
                  (L refSN [
                    "x"
                    "y"
                  ])
                ];
                guards = [
                  {
                    left = V "x";
                    op = "!=";
                    right = V "y";
                  }
                ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        {
          s0_s1 = tv res.model (
            res.atom "e" [
              "s0"
              "s1"
            ]
          );
          s1_s1 = tv res.model (
            res.atom "e" [
              "s1"
              "s1"
            ]
          );
        };
      expected = {
        s0_s1 = "T";
        s1_s1 = "F";
      };
    };

    # Multi-pass `prior` in `typedRelationalProgram`
    test-multi-pass-prior = {
      expr =
        let
          s1 = genRules.typedRelationalProgram {
            registries = regsS;
            relations = {
              reach = [ "s" ];
            };
            rules = [
              {
                name = "r";
                head = L "reach" [ "y" ];
                pos = [
                  (L refSN [
                    "x"
                    "y"
                  ])
                ];
              }
            ];
            complete = true;
            prior = null;
          };
          s2 = genRules.typedRelationalProgram {
            registries = { };
            relations = {
              warn = [ "s" ];
            };
            rules = [
              {
                name = "w";
                head = L "warn" [ "x" ];
                pos = [ (L "reach" [ "x" ]) ];
              }
            ];
            complete = true;
            prior = s1;
          };
        in
        {
          warn_s0 = tv s2.model (s2.atom "warn" [ "s0" ]);
          warn_s1 = tv s2.model (s2.atom "warn" [ "s1" ]);
        };
      expected = {
        warn_s0 = "F";
        warn_s1 = "T";
      };
    };

    # Refusal cells: unbound select/guard vars and undeclared guard field
    test-refuse-unbound-select-var = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS;
          relations = {
            r = [ "s" ];
          };
          rules = [
            {
              name = "bad";
              head = L "r" [ "x" ];
              pos = [ (L kindSRel [ "x" ]) ];
              selects = [
                {
                  var = "z";
                  selector = genSelect.kind kindS;
                }
              ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    test-refuse-unbound-guard-var = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS;
          relations = {
            r = [ "s" ];
          };
          rules = [
            {
              name = "bad";
              head = L "r" [ "x" ];
              pos = [ (L kindSRel [ "x" ]) ];
              guards = [
                {
                  left = V "x";
                  op = "=";
                  right = V "z";
                }
              ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    test-refuse-undeclared-guard-field = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS;
          relations = {
            r = [ "s" ];
          };
          rules = [
            {
              name = "bad";
              head = L "r" [ "x" ];
              pos = [ (L kindSRel [ "x" ]) ];
              guards = [
                {
                  left = {
                    var = "x";
                    field = "nonexistent";
                  };
                  op = "=";
                  right = {
                    lit = "prod";
                  };
                }
              ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # Wrong programs by every road:
    # - misspelt field in refRelation
    test-refuse-misspelt-ref-field = {
      expr = refused (genRules.refRelation kindS "n_typo");
      expected = true;
    };

    # - field of another kind in guard
    test-refuse-field-of-another-kind = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS // {
            h = {
              kind = kindH;
              entries = {
                h0 = ent "h0" { };
              };
            };
          };
          relations = {
            r = [ "h" ];
          };
          rules = [
            {
              name = "bad";
              head = L "r" [ "x" ];
              pos = [ (L kindHRel [ "x" ]) ];
              guards = [
                {
                  left = {
                    var = "x";
                    field = "env";
                  };
                  op = "=";
                  right = {
                    lit = "prod";
                  };
                }
              ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # - entity of another kind under the same/different id_hash
    test-refuse-entity-of-another-kind-constant = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS // {
            h = {
              kind = kindH;
              entries = {
                a = ent "h0" { };
              };
            };
          };
          relations = {
            r = [ "s" ];
          };
          rules = [
            {
              name = "bad";
              head = L "r" [ "x" ];
              pos = [
                {
                  rel = kindSRel;
                  args = [ { id = "h0"; } ];
                }
                (L kindSRel [ "x" ])
              ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # - cross-kind id_hash collision
    test-refuse-cross-kind-id-collision = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS // {
            h = {
              kind = kindH;
              entries = {
                a = ent "s0" { };
              };
            };
          };
          relations = {
            r = [
              "s"
              "h"
            ];
          };
          rules = [
            {
              name = "bad";
              head = L "r" [
                "x"
                "y"
              ];
              pos = [
                (L kindSRel [ "x" ])
                (L kindHRel [ "y" ])
              ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # - entity nobody registered
    test-refuse-unregistered-entity = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS;
          relations = {
            r = [ "s" ];
          };
          rules = [
            {
              name = "bad";
              head = L "r" [ "x" ];
              pos = [
                {
                  rel = kindSRel;
                  args = [ { id = "nobody"; } ];
                }
                (L kindSRel [ "x" ])
              ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # - wrong arity & undeclared relation
    test-refuse-wrong-arity-typed = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS;
          relations = {
            r = [ "s" ];
          };
          rules = [
            {
              name = "bad";
              head = L "r" [
                "x"
                "y"
              ];
              pos = [ (L kindSRel [ "x" ]) ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    test-refuse-undeclared-relation-typed = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = regsS;
          relations = {
            r = [ "s" ];
          };
          rules = [
            {
              name = "bad";
              head = L "r" [ "x" ];
              pos = [ (L "missingRel" [ "x" ]) ];
            }
          ];
          complete = true;
          prior = null;
        }
      );
      expected = true;
    };

    # - group named by a display name that two systems share (never a closed-world no)
    test-refuse-shared-display-name-group = {
      expr = refused (
        genRules.typedRelationalProgram {
          registries = {
            sysA = {
              kind = kindS;
              entries = {
                prod = ent "sysA-prod-id" {
                  n = null;
                  h = null;
                };
              };
            };
            sysB = {
              kind = kindH;
              entries = {
                prod = ent "sysB-prod-id" { };
              };
            };
          };
          relations = {
            q = [ "sysA" ];
          };
          rules = [
            {
              name = "q";
              head = L "q" [ "x" ];
              pos = [ (L kindSRel [ "x" ]) ];
            }
          ];
          complete = true;
          prior = null;
          aggregate = {
            groups = [ "prod" ];
            tuples = [
              {
                group = "prod";
                member = "sysA-prod-id";
                rel = "q";
                args = [ "sysA-prod-id" ];
                value = 1;
              }
            ];
          };
        }
      );
      expected = true;
    };

    # ── Gate repair cells (A: closed keys & typed operands, B: prior, C: single, B12: atom) ──

    # A / B1: closed keys on rule, door, aggregate, comparison, guard, select, literal
    test-closed-keys-refuse-misspelt-and-accept-right-twin = {
      expr =
        let
          good = genRules.typedRelationalProgram {
            registries = regsS;
            relations = {
              bad = [ "s" ];
            };
            rules = [
              {
                name = "r";
                head = L "bad" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "want";
                    };
                    op = "=";
                    right = {
                      lit = "prod";
                    };
                  }
                ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        {
          right = tv good.model (good.atom "bad" [ "s0" ]);
          guardTypo = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                bad = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "bad" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  guard = [ ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          negsTypo = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                bad = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "bad" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  negs = [ ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          doorTypo = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                bad = [ "s" ];
              };
              rules = [ ];
              complete = true;
              prior = null;
              interpretaton = [ ];
            }
          );
          bareStringArg = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                bad = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = {
                    rel = "bad";
                    args = [ "x" ];
                  };
                  pos = [ (L kindSRel [ "x" ]) ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          kindNameInSig = refused (
            genRules.typedRelationalProgram {
              registries = {
                services = {
                  kind = kindS;
                  entries = regsS.s.entries;
                };
              };
              relations = {
                bad = [ "s" ];
              };
              rules = [ ];
              complete = true;
              prior = null;
            }
          );
          badPrior = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                bad = [ "s" ];
              };
              rules = [ ];
              complete = true;
              prior = { };
            }
          );
        };
      expected = {
        right = "T";
        guardTypo = true;
        negsTypo = true;
        doorTypo = true;
        bareStringArg = true;
        kindNameInSig = true;
        badPrior = true;
      };
    };

    # A / B5: selector AST validation (including under `not` and `parentMatches`)
    test-selector-validation-and-right-twin = {
      expr =
        let
          kindS2 =
            let
              m2 = genIdentity.hashIdentity "schema-kind" [ "kind" "schema" ] (
                f: if f == "kind" then "s" else "second-schema"
              );
              self = {
                kind = "s";
                refs = { };
                options = {
                  want = {
                    type = {
                      name = "str";
                    };
                  };
                };
                __sealed = { };
                __mint = {
                  minted = m2;
                };
                __kindSelf = _: self;
                __kindAncestors = { };
              };
            in
            self;
          rightSel = genRules.typedRelationalProgram {
            registries = regsS;
            relations = {
              hit = [ "s" ];
            };
            rules = [
              {
                name = "r";
                head = L "hit" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                selects = [
                  {
                    var = "x";
                    selector = genSelect.not (genSelect.attrs { want = "staging"; });
                  }
                ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        {
          right = tv rightSel.model (rightSel.atom "hit" [ "s0" ]);
          misspeltFieldUnderNot = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                hit = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  selects = [
                    {
                      var = "x";
                      selector = genSelect.not (genSelect.attrs { teir = "staging"; });
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          kindOfSecondSameName = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                hit = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  selects = [
                    {
                      var = "x";
                      selector = genSelect.kind kindS2;
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          unregisteredNode = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                hit = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  selects = [
                    {
                      var = "x";
                      selector = genSelect.node kindS (ent "ghost" { });
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          parentWithoutParentField = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                hit = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  selects = [
                    {
                      var = "x";
                      selector = genSelect.parentMatches (genSelect.attrs { env = "prod"; });
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
        };
      expected = {
        right = "T";
        misspeltFieldUnderNot = true;
        kindOfSecondSameName = true;
        unregisteredNode = true;
        parentWithoutParentField = true;
      };
    };

    # A / B6: guard operand & operator validation (empty registry, type mismatch, ref-as-field, unregistered id)
    test-guard-validation-and-right-twin = {
      expr =
        let
          emptyRegs = {
            s = {
              kind = kindS;
              entries = { };
            };
          };
          right = genRules.typedRelationalProgram {
            registries = regsS;
            relations = {
              hit = [ "s" ];
            };
            rules = [
              {
                name = "r";
                head = L "hit" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                    };
                    op = "=";
                    right = {
                      id = "s0";
                    };
                  }
                ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        {
          right = tv right.model (right.atom "hit" [ "s0" ]);
          unknownOpEmptyReg = refused (
            genRules.typedRelationalProgram {
              registries = emptyRegs;
              relations = {
                hit = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  guards = [
                    {
                      left = {
                        var = "x";
                        field = "tier";
                      };
                      op = "~=";
                      right = {
                        lit = "prod";
                      };
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          refFieldInGuard = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                hit = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  guards = [
                    {
                      left = {
                        var = "x";
                        field = "n";
                      };
                      op = "!=";
                      right = {
                        lit = "x";
                      };
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          orderOnNonNumericRefused = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                hit = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  guards = [
                    {
                      left = {
                        var = "x";
                        field = "want";
                      };
                      op = "<";
                      right = {
                        lit = 1024;
                      };
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          unregisteredIdInGuard = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                hit = [ "s" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                  guards = [
                    {
                      left = {
                        var = "x";
                      };
                      op = "!=";
                      right = {
                        id = "ghost";
                      };
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
        };
      expected = {
        right = "T";
        unknownOpEmptyReg = true;
        refFieldInGuard = true;
        orderOnNonNumericRefused = true;
        unregisteredIdInGuard = true;
      };
    };

    # B / B2 + B3 + B4: prior repeated rule name, changed registry refusal, guard/select on prior relation
    test-prior-repeated-name-changed-reg-and-filter-on-prior = {
      expr =
        let
          p1 = genRules.typedRelationalProgram {
            registries = regsS;
            relations = {
              p = [ "s" ];
            };
            rules = [
              {
                name = "r";
                head = L "p" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "tag";
                    };
                    op = "=";
                    right = {
                      lit = "web";
                    };
                  }
                ];
              }
            ];
            complete = false;
            prior = null;
          };
          p2 = genRules.typedRelationalProgram {
            registries = { };
            relations = {
              q = [ "s" ];
              fromPrior = [ "s" ];
            };
            rules = [
              {
                name = "r";
                head = L "q" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "tag";
                    };
                    op = "=";
                    right = {
                      lit = "db";
                    };
                  }
                ];
              }
              {
                name = "usePrior";
                head = L "fromPrior" [ "x" ];
                pos = [ (L "p" [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "tag";
                    };
                    op = "=";
                    right = {
                      lit = "web";
                    };
                  }
                ];
              }
            ];
            complete = true;
            prior = p1;
          };
          regsChanged = {
            s = {
              kind = kindS;
              entries = regsS.s.entries // {
                extra = ent "s99" {
                  tier = "prod";
                  n = null;
                  h = null;
                };
              };
            };
          };
        in
        {
          qS0 = tv p2.model (p2.atom "q" [ "s0" ]);
          qS1 = tv p2.model (p2.atom "q" [ "s1" ]);
          fromPriorS0 = tv p2.model (p2.atom "fromPrior" [ "s0" ]);
          changedRegRefused = refused (
            genRules.typedRelationalProgram {
              registries = regsChanged;
              relations = {
                q = [ "s" ];
              };
              rules = [
                {
                  name = "r2";
                  head = L "q" [ "x" ];
                  pos = [ (L kindSRel [ "x" ]) ];
                }
              ];
              complete = true;
              prior = p1;
            }
          );
        };
      expected = {
        qS0 = "F";
        qS1 = "T";
        fromPriorS0 = "T";
        changedRegRefused = true;
      };
    };

    # C / B7 + B8 + B9 + B11 + B12: aggregate.facts, two registries one kind, container refs, atom checks
    test-aggregate-facts-unique-kind-containers-and-atom = {
      expr =
        let
          kindTarget = mkKind "target" {
            refs = { };
            options = { };
          };
          kindHolder = mkKind "holder" {
            refs = {
              listR = {
                refKind = "target";
                type = {
                  name = "listOf";
                };
              };
              setR = {
                refKind = "target";
                type = {
                  name = "setOf(declarationOf \"target\")";
                  isSetOf = true;
                };
              };
              attrsR = {
                refKind = "target";
                type = {
                  name = "attrsOf";
                };
              };
            };
            options = { };
          };
          t0 = ent "t0" { };
          t1 = ent "t1" { };
          regsC = {
            holder = {
              kind = kindHolder;
              entries = {
                h0 = ent "h0" {
                  listR = [ t0 ];
                  setR = [ ];
                  attrsR = {
                    a = t1;
                  };
                };
              };
            };
            target = {
              kind = kindTarget;
              entries = {
                inherit t0 t1;
              };
            };
          };
          p1 = genRules.typedRelationalProgram {
            registries = regsC;
            relations = {
              seen = [
                "holder"
                "target"
              ];
              ok = [ "holder" ];
            };
            rules = [
              {
                name = "l";
                head = L "seen" [
                  "x"
                  "y"
                ];
                pos = [
                  (L (genRules.refRelation kindHolder "listR") [
                    "x"
                    "y"
                  ])
                ];
              }
              {
                name = "s";
                head = L "seen" [
                  "x"
                  "y"
                ];
                pos = [
                  (L (genRules.refRelation kindHolder "setR") [
                    "x"
                    "y"
                  ])
                ];
              }
              {
                name = "a";
                head = L "seen" [
                  "x"
                  "y"
                ];
                pos = [
                  (L (genRules.refRelation kindHolder "attrsR") [
                    "x"
                    "y"
                  ])
                ];
              }
              {
                name = "ok";
                head = L "ok" [ "x" ];
                pos = [ (L (genRules.kindRelation kindHolder) [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
            aggregate = {
              groups = [ "h0" ];
              tuples = [
                {
                  group = "h0";
                  member = "h0";
                  rel = "ok";
                  args = [ "h0" ];
                  value = 2;
                }
              ];
              comparison = {
                measure = "sum";
                op = ">=";
                bound = 2;
              };
            };
          };
          p2 = genRules.typedRelationalProgram {
            registries = regsC;
            facts = {
              aggOk = p1.aggregate.facts "holder";
            };
            relations = {
              final = [ "holder" ];
            };
            rules = [
              {
                name = "f";
                head = L "final" [ "x" ];
                pos = [ (L "aggOk" [ "x" ]) ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        {
          seenT0 = tv p1.model (
            p1.atom "seen" [
              "h0"
              "t0"
            ]
          );
          seenT1 = tv p1.model (
            p1.atom "seen" [
              "h0"
              "t1"
            ]
          );
          aggFedRule = tv p2.model (p2.atom "final" [ "h0" ]);
          atomMisspelt = refused (
            p1.atom "seenn" [
              "h0"
              "t0"
            ]
          );
          atomWrongArity = refused (p1.atom "seen" [ "h0" ]);
          atomUnregistered = refused (
            p1.atom "seen" [
              "h0"
              "ghost"
            ]
          );
          twoRegsOneKindRefused = refused (
            genRules.typedRelationalProgram {
              registries = {
                tA = {
                  kind = kindTarget;
                  entries = {
                    inherit t0;
                  };
                };
                tB = {
                  kind = kindTarget;
                  entries = {
                    inherit t1;
                  };
                };
              };
              relations = {
                q = [ "tA" ];
              };
              rules = [ ];
              complete = true;
              prior = null;
            }
          );
          misspeltAggGroupRefused = refused (
            genRules.typedRelationalProgram {
              registries = regsC;
              relations = {
                ok = [ "holder" ];
              };
              rules = [ ];
              complete = true;
              prior = null;
              aggregate = {
                groups = [ "mian" ];
                tuples = [ ];
                comparison = {
                  measure = "count";
                  op = "<=";
                  bound = 0;
                };
              };
            }
          );
        };
      expected = {
        seenT0 = "T";
        seenT1 = "T";
        aggFedRule = "T";
        atomMisspelt = true;
        atomWrongArity = true;
        atomUnregistered = true;
        twoRegsOneKindRefused = true;
        misspeltAggGroupRefused = true;
      };
    };

    # Round-3 contract cells (R1 when + 3-pass, R3 coercedTo + list ref, R4 undefined join, R5 mixed field)
    test-round3-when-three-pass-coerced-list-undefined-and-mixed = {
      expr =
        let
          kindM = mkKind "m" {
            refs = {
              targets = {
                refKind = "h";
                type = {
                  name = "listOf";
                };
              };
            };
            options = {
              num = {
                type = {
                  name = "coercedTo";
                  nestedTypes.finalType = {
                    name = "int";
                    check = builtins.isInt;
                  };
                };
              };
              mixed = {
                type = {
                  name = "either";
                  check = v: builtins.isInt v || builtins.isString v;
                };
              };
              tag = {
                type = {
                  name = "str";
                  check = builtins.isString;
                };
              };
            };
          };
          kindMRel = genRules.kindRelation kindM;
          h0 = ent "h0" { };
          regsM = {
            m = {
              kind = kindM;
              entries = {
                a = ent "m0" {
                  num = 80;
                  mixed = 80;
                  tag = "web";
                  targets = [ h0 ];
                };
                b = ent "m1" {
                  num = 443;
                  mixed = "80";
                  tag = "db";
                  targets = [ ];
                };
              };
            };
            h = {
              kind = kindH;
              entries = {
                main = h0;
              };
            };
          };
          regsMChanged = regsM // {
            m = {
              kind = kindM;
              entries = regsM.m.entries // {
                b = ent "m1" {
                  num = 443;
                  mixed = "80";
                  tag = "changed";
                  targets = [ ];
                };
              };
            };
          };
          p1 = genRules.typedRelationalProgram {
            registries = regsM;
            relations = {
              p = [ "m" ];
            };
            rules = [
              {
                name = "p1";
                head = L "p" [ "x" ];
                pos = [ (L kindMRel [ "x" ]) ];
                selects = [
                  {
                    var = "x";
                    selector = genSelect.when (id: id == "m0");
                  }
                ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "tag";
                    };
                    op = "=";
                    right = {
                      lit = "web";
                    };
                  }
                ];
              }
            ];
            complete = false;
            prior = null;
          };
          p2 = genRules.typedRelationalProgram {
            registries = {
              h = regsM.h;
            };
            relations = {
              q = [ "h" ];
            };
            rules = [
              {
                name = "q2";
                head = L "q" [ "y" ];
                pos = [ (L kindHRel [ "y" ]) ];
              }
            ];
            complete = false;
            prior = p1;
          };
          p3Changed = genRules.typedRelationalProgram {
            registries = regsMChanged;
            relations = {
              r = [ "m" ];
            };
            rules = [
              {
                name = "r3";
                head = L "r" [ "x" ];
                pos = [ (L "p" [ "x" ]) ];
              }
            ];
            complete = true;
            prior = p2;
          };
          mixedProg = genRules.typedRelationalProgram {
            registries = regsM;
            facts = {
              undec = {
                signature = [ "m" ];
                tuples = [ ];
                undefined = [ [ "m0" ] ];
              };
            };
            relations = {
              eqHit = [ "m" ];
              neqHit = [ "m" ];
              undefHit = [ "m" ];
            };
            rules = [
              {
                name = "eq";
                head = L "eqHit" [ "x" ];
                pos = [ (L kindMRel [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "mixed";
                    };
                    op = "=";
                    right = {
                      lit = 80;
                    };
                  }
                ];
              }
              {
                name = "neq";
                head = L "neqHit" [ "x" ];
                pos = [ (L kindMRel [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "mixed";
                    };
                    op = "!=";
                    right = {
                      lit = 80;
                    };
                  }
                ];
              }
              {
                name = "uh";
                head = L "undefHit" [ "x" ];
                pos = [ (L "undec" [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "num";
                    };
                    op = "=";
                    right = {
                      lit = 80;
                    };
                  }
                ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        {
          threePassChangedRefused = refused p3Changed;
          coercedStrRefused = refused (
            genRules.typedRelationalProgram {
              registries = regsM;
              relations = {
                hit = [ "m" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindMRel [ "x" ]) ];
                  selects = [
                    {
                      var = "x";
                      selector = genSelect.attrs { num = "80"; };
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          listRefDisplayRefused = refused (
            genRules.typedRelationalProgram {
              registries = regsM;
              relations = {
                hit = [ "m" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindMRel [ "x" ]) ];
                  selects = [
                    {
                      var = "x";
                      selector = genSelect.attrs { targets = [ "main" ]; };
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          mixedOrderRefused = refused (
            genRules.typedRelationalProgram {
              registries = regsM;
              relations = {
                hit = [ "m" ];
              };
              rules = [
                {
                  name = "r";
                  head = L "hit" [ "x" ];
                  pos = [ (L kindMRel [ "x" ]) ];
                  guards = [
                    {
                      left = {
                        var = "x";
                        field = "mixed";
                      };
                      op = "<";
                      right = {
                        lit = 1024;
                      };
                    }
                  ];
                }
              ];
              complete = true;
              prior = null;
            }
          );
          mixedEqM0 = tv mixedProg.model (mixedProg.atom "eqHit" [ "m0" ]);
          mixedEqM1 = tv mixedProg.model (mixedProg.atom "eqHit" [ "m1" ]);
          mixedNeqM1 = tv mixedProg.model (mixedProg.atom "neqHit" [ "m1" ]);
          undefPreserved = tv mixedProg.model (mixedProg.atom "undefHit" [ "m0" ]);
        };
      expected = {
        threePassChangedRefused = true;
        coercedStrRefused = true;
        listRefDisplayRefused = true;
        mixedOrderRefused = true;
        mixedEqM0 = "T";
        mixedEqM1 = "F";
        mixedNeqM1 = "T";
        undefPreserved = "U";
      };
    };

    # Fourth-head six holes + guard over prior with both true & undefined tuples
    test-fourth-head-six-holes-and-prior-guard = {
      expr =
        let
          pTrueUndef = genRules.typedRelationalProgram {
            registries = regsS;
            facts = {
              seed = {
                signature = [ "s" ];
                tuples = [ [ "s0" ] ];
                undefined = [ [ "s1" ] ];
              };
            };
            relations = {
              cand = [ "s" ];
            };
            rules = [
              {
                name = "c";
                head = L "cand" [ "x" ];
                pos = [ (L "seed" [ "x" ]) ];
              }
            ];
            complete = false;
            prior = null;
          };
          pGuarded = genRules.typedRelationalProgram {
            registries = { };
            relations = {
              out = [ "s" ];
            };
            rules = [
              {
                name = "g";
                head = L "out" [ "x" ];
                pos = [ (L "cand" [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "want";
                    };
                    op = "=";
                    right = {
                      lit = "prod";
                    };
                  }
                ];
              }
            ];
            complete = true;
            prior = pTrueUndef;
          };
          pOpenPrior = genRules.typedRelationalProgram {
            registries = regsS;
            relations = {
              openNeg = [ "s" ];
              w = [ "s" ];
            };
            rules = [
              {
                name = "w";
                head = L "w" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                neg = [ (L "openNeg" [ "x" ]) ];
              }
            ];
            complete = false;
            prior = null;
          };
          pWithheldJoin = genRules.typedRelationalProgram {
            registries = { };
            relations = {
              wOut = [ "s" ];
            };
            rules = [
              {
                name = "wo";
                head = L "wOut" [ "x" ];
                pos = [ (L "w" [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "want";
                    };
                    op = "=";
                    right = {
                      lit = "prod";
                    };
                  }
                ];
              }
            ];
            complete = false;
            prior = pOpenPrior;
          };
        in
        {
          trueTuple = tv pGuarded.model (pGuarded.atom "out" [ "s0" ]);
          undefTuple = tv pGuarded.model (pGuarded.atom "out" [ "s1" ]);
          withheldOut =
            !(builtins.tryEval (tv pWithheldJoin.model (pWithheldJoin.atom "wOut" [ "s0" ]))).success;
          rawPriorRefused = refused (
            genRules.typedRelationalProgram {
              registries = { };
              relations = {
                x = [ "s" ];
              };
              rules = [ ];
              complete = true;
              prior = pTrueUndef.solved;
            }
          );
          sameKindNewNameRefused = refused (
            genRules.typedRelationalProgram {
              registries = {
                sAlias = regsS.s;
              };
              relations = {
                x = [ "sAlias" ];
              };
              rules = [ ];
              complete = true;
              prior = pTrueUndef;
            }
          );
          sameRegPassedAgainRefused = refused (
            genRules.typedRelationalProgram {
              registries = regsS;
              relations = {
                x = [ "s" ];
              };
              rules = [ ];
              complete = true;
              prior = pTrueUndef;
            }
          );
          collidingIdUsedPriorRegRefused = refused (
            genRules.typedRelationalProgram {
              registries = {
                h = {
                  kind = kindH;
                  entries = {
                    dup = ent "s0" { };
                  };
                };
              };
              relations = {
                x = [ "h" ];
              };
              rules = [
                {
                  name = "x";
                  head = L "x" [ "y" ];
                  pos = [ (L kindHRel [ "y" ]) ];
                }
              ];
              complete = true;
              prior = pTrueUndef;
            }
          );
        };
      expected = {
        trueTuple = "T";
        undefTuple = "U";
        withheldOut = true;
        rawPriorRefused = true;
        sameKindNewNameRefused = true;
        sameRegPassedAgainRefused = true;
        collidingIdUsedPriorRegRefused = true;
      };
    };

    # Fifth-head cells: B1 (undefined fact, true interp, agg.facts undecided guarded later),
    # B2 (sel.attrs ref by id_hash positive & under not), and unused registry laziness
    test-fifth-head-lost-facts-sel-ref-by-id-and-unused-reg = {
      expr =
        let
          pFactsAndInterp = genRules.typedRelationalProgram {
            registries = regsS // {
              h = {
                kind = kindH;
                entries = {
                  h0 = ent "h0" { };
                };
              };
              unusedLazy = {
                kind = mkKind "unused" { };
                entries = {
                  bad = throw "unused registry entry MUST NOT be forced";
                };
              };
            };
            facts = {
              fUndef = {
                signature = [ "s" ];
                tuples = [ [ "s1" ] ];
                undefined = [ [ "s0" ] ];
              };
            };
            relations = {
              base = [ "s" ];
              fromInterp = [ "s" ];
              forAgg = [ "s" ];
            };
            rules = [
              {
                name = "b";
                head = L "base" [ "x" ];
                pos = [ (L "fUndef" [ "x" ]) ];
              }
              {
                name = "fi";
                head = L "fromInterp" [ "x" ];
                pos = [ (L "base" [ "x" ]) ];
              }
              {
                name = "fa";
                head = L "forAgg" [ "x" ];
                pos = [ (L "fUndef" [ "x" ]) ];
              }
            ];
            interpretation = [
              {
                rel = "fromInterp";
                args = [ "s0" ];
                verdict = "true";
              }
            ];
            complete = true;
            prior = null;
            aggregate = {
              groups = [ "s0" ];
              tuples = [
                {
                  group = "s0";
                  member = "s0";
                  rel = "forAgg";
                  args = [ "s0" ];
                  value = 5;
                }
              ];
              comparison = {
                measure = "sum";
                op = ">=";
                bound = 4;
              };
            };
          };
          regsWithH0 = {
            s = {
              kind = kindS;
              entries = {
                a = ent "s0" {
                  n = null;
                  h = ent "h0" { };
                  env = null;
                  want = "prod";
                  tag = "web";
                };
                b = ent "s1" {
                  n = null;
                  h = null;
                  env = "prod";
                  want = "prod";
                  tag = "db";
                };
              };
            };
            h = {
              kind = kindH;
              entries = {
                main = ent "h0" { };
              };
            };
          };
          pNext = genRules.typedRelationalProgram {
            registries = { };
            facts = {
              aggUndec = pFactsAndInterp.aggregate.facts "s";
            };
            relations = {
              k2Unguarded = [ "s" ];
              k2Guarded = [ "s" ];
              k4Unguarded = [ "s" ];
              k4Guarded = [ "s" ];
              t2Unguarded = [ "s" ];
              t2Guarded = [ "s" ];
            };
            rules = [
              {
                name = "k2u";
                head = L "k2Unguarded" [ "x" ];
                pos = [ (L "base" [ "x" ]) ];
              }
              {
                name = "k2g";
                head = L "k2Guarded" [ "x" ];
                pos = [ (L "base" [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "want";
                    };
                    op = "=";
                    right = {
                      lit = "prod";
                    };
                  }
                ];
              }
              {
                name = "k4u";
                head = L "k4Unguarded" [ "x" ];
                pos = [ (L "fromInterp" [ "x" ]) ];
              }
              {
                name = "k4g";
                head = L "k4Guarded" [ "x" ];
                pos = [ (L "fromInterp" [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "want";
                    };
                    op = "=";
                    right = {
                      lit = "prod";
                    };
                  }
                ];
              }
              {
                name = "t2u";
                head = L "t2Unguarded" [ "x" ];
                pos = [ (L "aggUndec" [ "x" ]) ];
              }
              {
                name = "t2g";
                head = L "t2Guarded" [ "x" ];
                pos = [ (L "aggUndec" [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "want";
                    };
                    op = "=";
                    right = {
                      lit = "prod";
                    };
                  }
                ];
              }
            ];
            complete = true;
            prior = pFactsAndInterp;
          };
          pSelId = genRules.typedRelationalProgram {
            registries = regsWithH0;
            relations = {
              byId = [ "s" ];
              notById = [ "s" ];
            };
            rules = [
              {
                name = "bi";
                head = L "byId" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                selects = [
                  {
                    var = "x";
                    selector = genSelect.attrs { h = "h0"; };
                  }
                ];
              }
              {
                name = "nbi";
                head = L "notById" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                selects = [
                  {
                    var = "x";
                    selector = genSelect.not (genSelect.attrs { h = "h0"; });
                  }
                ];
              }
            ];
            complete = true;
            prior = null;
          };
        in
        {
          k2 = [
            (tv pNext.model (pNext.atom "k2Unguarded" [ "s0" ]))
            (tv pNext.model (pNext.atom "k2Guarded" [ "s0" ]))
          ];
          k4 = [
            (tv pNext.model (pNext.atom "k4Unguarded" [ "s0" ]))
            (tv pNext.model (pNext.atom "k4Guarded" [ "s0" ]))
          ];
          t2 = [
            (tv pNext.model (pNext.atom "t2Unguarded" [ "s0" ]))
            (tv pNext.model (pNext.atom "t2Guarded" [ "s0" ]))
          ];
          byIdS0 = tv pSelId.model (pSelId.atom "byId" [ "s0" ]);
          byIdS1 = tv pSelId.model (pSelId.atom "byId" [ "s1" ]);
          notByIdS0 = tv pSelId.model (pSelId.atom "notById" [ "s0" ]);
          notByIdS1 = tv pSelId.model (pSelId.atom "notById" [ "s1" ]);
        };
      expected = {
        k2 = [
          "U"
          "U"
        ];
        k4 = [
          "T"
          "T"
        ];
        t2 = [
          "U"
          "U"
        ];
        byIdS0 = "T";
        byIdS1 = "F";
        notByIdS0 = "F";
        notByIdS1 = "T";
      };
    };

    # The selector walk is strict below `and` / `any` / `not`; a reference is compared by id on both
    # sides; what the prior leaves possible (interpreted, withheld) joins under a later guard.
    test-selector-walk-strict-ref-one-form-and-prior-possible = {
      expr =
        let
          run =
            a:
            genRules.typedRelationalProgram (
              {
                registries = regsS;
                relations = {
                  ok = [ "s" ];
                };
                rules = [ ];
                complete = true;
                prior = null;
              }
              // a
            );
          rule =
            name: extra:
            {
              inherit name;
              head = L name [ "x" ];
              pos = [ (L kindSRel [ "x" ]) ];
            }
            // extra;
          read =
            r: rel:
            map (i: tv r.model (r.atom rel [ i ])) [
              "s0"
              "s1"
            ];
          selecting =
            registries: selector:
            run {
              inherit registries;
              rules = [
                (rule "ok" {
                  selects = [
                    {
                      var = "x";
                      inherit selector;
                    }
                  ];
                })
              ];
            };
          kindSized = mkKind "sized" {
            options.size.type = {
              name = "int";
              check = builtins.isInt;
            };
          };
          typo = genSelect.attrs { tga = "web"; };
          nobody = genSelect.attrs { tag = "nobody"; };
          heldAs = n: {
            s = {
              kind = kindS;
              entries = {
                a = ent "s0" { inherit n; };
                b = ent "s1" { n = null; };
              };
            };
          };
          byId = genSelect.attrs { n = "s1"; };
          later =
            prior: rel:
            read (run {
              registries = { };
              inherit prior;
              relations = {
                late = [ "s" ];
              };
              rules = [
                {
                  name = "late";
                  head = L "late" [ "x" ];
                  pos = [ (L rel [ "x" ]) ];
                  guards = [
                    {
                      left = {
                        var = "x";
                        field = "want";
                      };
                      op = "=";
                      right.lit = "prod";
                    }
                  ];
                }
              ];
            }) "late";
          onlyS1 = {
            guards = [
              {
                left = V "x";
                op = "=";
                right.id = "s1";
              }
            ];
          };
        in
        {
          walk = map (sel: refused (selecting regsS sel).declarations) [
            (genSelect.anyOf [
              genSelect.star
              typo
            ])
            (genSelect.and [
              nobody
              typo
            ])
            (genSelect.not (
              genSelect.and [
                nobody
                typo
              ]
            ))
            (genSelect.anyOf [
              genSelect.star
              nobody
            ])
          ];
          fieldById = read (selecting (heldAs "s1") byId) "ok";
          fieldByIdNot = read (selecting (heldAs "s1") (genSelect.not byId)) "ok";
          fieldByCopy = read (selecting (heldAs (
            ent "s1" { memo = throw "unread field of a reference"; }
          )) byId) "ok";
          interpreted = later (run {
            rules = [ (rule "ok" onlyS1) ];
            interpretation = [
              {
                rel = "ok";
                args = [ "s0" ];
                verdict = "undefined";
              }
            ];
          }) "ok";
          withheld = later (run {
            relations = {
              ok = [ "s" ];
              never = [ "s" ];
            };
            rules = [ (rule "ok" { neg = [ (L "never" [ "x" ]) ]; }) ];
            complete = false;
          }) "ok";
          sameKindUnderANewName =
            refused
              (run {
                registries = {
                  s2 = regsS.s;
                };
                prior = run { rules = [ (rule "ok" { }) ]; };
                relations = {
                  late = [ "s" ];
                };
              }).declarations;
          less = read (run {
            registries = {
              s = {
                kind = kindSized;
                entries = {
                  a = ent "s0" { size = 1; };
                  b = ent "s1" { size = 3; };
                };
              };
            };
            rules = [
              (rule "ok" {
                pos = [ (L (genRules.kindRelation kindSized) [ "x" ]) ];
                guards = [
                  {
                    left = {
                      var = "x";
                      field = "size";
                    };
                    op = "<";
                    right.lit = 2;
                  }
                ];
              })
            ];
          }) "ok";
        };
      expected = {
        walk = [
          true
          true
          true
          false
        ];
        fieldById = [
          "T"
          "F"
        ];
        fieldByIdNot = [
          "F"
          "T"
        ];
        fieldByCopy = [
          "T"
          "F"
        ];
        interpreted = [
          "U"
          "T"
        ];
        withheld = [
          "T"
          "T"
        ];
        sameKindUnderANewName = true;
        less = [
          "T"
          "F"
        ];
      };
    };

    test-mutual-ref-wrong-target-refused-by-id = {
      expr =
        let
          regsMutual = {
            h = {
              kind = kindH;
              entries.h0 = ent "h0" { };
            };
            s = {
              kind = kindS;
              entries = {
                a = ent "s0" {
                  n = regsMutual.s.entries.b;
                  h = null;
                  env = null;
                  want = "prod";
                  tag = "web";
                };
                b = ent "s1" {
                  n = regsMutual.s.entries.a;
                  h = null;
                  env = null;
                  want = "prod";
                  tag = "db";
                };
              };
            };
          };
        in
        refused
          (genRules.typedRelationalProgram {
            registries = regsMutual;
            relations.ok = [ "s" ];
            rules = [
              {
                name = "ok";
                head = L "ok" [ "x" ];
                pos = [ (L kindSRel [ "x" ]) ];
                selects = [
                  {
                    var = "x";
                    selector = genSelect.attrs { h = regsMutual.s.entries.a; };
                  }
                ];
              }
            ];
            complete = true;
            prior = null;
          }).declarations;
      expected = true;
    };
  };
}
