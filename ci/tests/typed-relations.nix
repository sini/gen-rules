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
            registries = regsS;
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
  };
}
