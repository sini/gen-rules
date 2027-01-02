# Unsourced received coordinates must not alias memo rows.
{
  genRules,
  genProgram,
  ...
}@args:
let
  f = import ./_fixtures/terminal.nix args;
  inherit (f) mk src;
  R = genRules;
  program = genProgram;
  sx = src "x";
  sb1 = src "b1";
  sb2 = src "b2";
  st1 = src "t1";
  st2 = src "t2";
  readOut = res: if res ? left then { refused = res.left.code; } else res.right.output;
  cnf0 = {
    aspect = "fw";
    key = "terminal";
  };
  rules = {
    r1 =
      {
        thimble,
        tag ? "default",
      }:
      [
        {
          ctor = "realize";
          target = "${thimble}:${tag}";
        }
      ];
    rUnused =
      {
        thimble,
        unused ? "u",
      }:
      [
        {
          ctor = "realize";
          target = thimble;
        }
      ];
    rOpen = args: [
      {
        ctor = "realize";
        target = "${args.thimble or "d"}:${args.tag or "none"}:${args.bobbin or "nb"}";
      }
    ];
    rFn =
      {
        thimble,
        fn ? (n: n),
      }:
      [
        {
          ctor = "realize";
          target = "${thimble}:${toString (fn 1)}";
        }
      ];
    rNested =
      {
        thimble,
        tag ? "default",
      }:
      [
        {
          ctor = "realize";
          target = {
            instantiate =
              {
                name ? "t",
              }:
              "${thimble}:${tag}:${name}";
          };
        }
      ];
    rOpenNested = args: [
      {
        ctor = "realize";
        target = {
          instantiate =
            {
              name ? "t",
            }:
            "${args.thimble or "d"}:${args.tag or "none"}:${name}";
        };
      }
    ];
  };
  base = mk {
    inherit rules;
    at = [ ];
  };
  unplanned = mk {
    inherit rules;
    at = [ ];
    planned = false;
  };
  id1 = base.cfg.rules.r1.body.id;
  idUnused = base.cfg.rules.rUnused.body.id;
  idOpen = base.cfg.rules.rOpen.body.id;
  idFn = base.cfg.rules.rFn.body.id;
  idNested = base.cfg.rules.rNested.body.id;
  idOpenNested = base.cfg.rules.rOpenNested.body.id;
in
{
  flake.tests.memo-unsourced = {
    test-unsourced-present-formal-agrees-with-unplanned = {
      expr =
        let
          c = mk {
            inherit rules;
            at = [ ];
            extraRows = [
              {
                context = {
                  thimble = "x";
                  tag = "t1";
                };
                sources = {
                  thimble = sx;
                };
              }
            ];
          };
          callU2 = {
            id = id1;
            context = {
              thimble = "x";
              tag = "t2";
            };
            sources = {
              thimble = sx;
            };
          };
        in
        {
          planned = readOut (c.door callU2);
          unplanned = readOut (unplanned.door callU2);
        };
      expected = {
        planned = [
          {
            ctor = "realize";
            target = "x:t2";
          }
        ];
        unplanned = [
          {
            ctor = "realize";
            target = "x:t2";
          }
        ];
      };
    };

    test-unsourced-omitted-row-present-call-agrees-with-unplanned = {
      expr =
        let
          c = mk {
            inherit rules;
            at = [ ];
            extraRows = [
              {
                context = {
                  thimble = "x";
                };
                sources = {
                  thimble = sx;
                };
              }
            ];
          };
          callOmitted = {
            id = id1;
            context = {
              thimble = "x";
            };
            sources = {
              thimble = sx;
            };
          };
          callPresentUnsourced = {
            id = id1;
            context = {
              thimble = "x";
              tag = "t1";
            };
            sources = {
              thimble = sx;
            };
          };
        in
        {
          omittedHit = readOut (c.door callOmitted);
          presentPlanned = readOut (c.door callPresentUnsourced);
          presentUnplanned = readOut (unplanned.door callPresentUnsourced);
        };
      expected = {
        omittedHit = [
          {
            ctor = "realize";
            target = "x:default";
          }
        ];
        presentPlanned = [
          {
            ctor = "realize";
            target = "x:t1";
          }
        ];
        presentUnplanned = [
          {
            ctor = "realize";
            target = "x:t1";
          }
        ];
      };
    };

    test-unsourced-open-declared-null-agrees-with-unplanned = {
      expr =
        let
          bodyOpen = program.admit {
            name = "terminal";
            declared = [
              "thimble"
              "bobbin"
            ];
            clauses = [ base.cfg.rules.rOpen ];
          };
          doorPlanned = R.mkApply {
            inherit (base.cfg) lambdas;
            cnf = cnf0;
            declared = null;
            nodeKinds = null;
            plan = {
              body = bodyOpen;
              at = [
                {
                  context = {
                    thimble = "x";
                    tag = "t1";
                  };
                  sources = {
                    thimble = sx;
                  };
                }
              ];
            };
          };
          doorUnplanned = R.mkApply {
            inherit (base.cfg) lambdas;
            cnf = cnf0;
            declared = null;
            nodeKinds = null;
            plan = null;
          };
          callU2 = {
            id = idOpen;
            context = {
              thimble = "x";
              tag = "t2";
            };
            sources = {
              thimble = sx;
            };
          };
        in
        {
          planned = readOut (doorPlanned callU2);
          unplanned = readOut (doorUnplanned callU2);
        };
      expected = {
        planned = [
          {
            ctor = "realize";
            target = "x:t2:nb";
          }
        ];
        unplanned = [
          {
            ctor = "realize";
            target = "x:t2:nb";
          }
        ];
      };
    };

    test-unsourced-open-nodekinds-intersection-ignores-irrelevant-coord = {
      expr =
        let
          bodyOpen = program.admit {
            name = "terminal";
            declared = [
              "thimble"
              "bobbin"
            ];
            clauses = [ base.cfg.rules.rOpen ];
          };
          doorNk = R.mkApply {
            inherit (base.cfg) lambdas;
            cnf = cnf0;
            declared = [
              "thimble"
              "bobbin"
            ];
            nodeKinds = [ "thimble" ];
            plan = {
              body = bodyOpen;
              at = [
                {
                  context = {
                    thimble = "x";
                    bobbin = "b1";
                  };
                  sources = {
                    thimble = sx;
                  };
                }
              ];
            };
          };
          callNk = {
            id = idOpen;
            context = {
              thimble = "x";
              bobbin = "b1";
            };
            sources = {
              thimble = sx;
            };
          };
        in
        readOut (doorNk callNk);
      expected = [
        {
          ctor = "realize";
          target = "x:none:nb";
        }
      ];
    };

    test-unasked-throwing-formal-stays-unforced = {
      expr =
        let
          c = mk {
            inherit rules;
            at = [ ];
            extraRows = [
              {
                context = {
                  thimble = "x";
                  unused = throw "UNASKED_ROW";
                };
                sources = {
                  thimble = sx;
                  unused = st1;
                };
              }
            ];
          };
        in
        {
          absent = readOut (
            c.door {
              id = idUnused;
              context = {
                thimble = "x";
              };
              sources = {
                thimble = sx;
              };
            }
          );
          presentUnsourced = readOut (
            c.door {
              id = idUnused;
              context = {
                thimble = "x";
                unused = throw "UNASKED";
              };
              sources = {
                thimble = sx;
              };
            }
          );
          presentSourced = readOut (
            c.door {
              id = idUnused;
              context = {
                thimble = "x";
                unused = throw "UNASKED";
              };
              sources = {
                thimble = sx;
                unused = st1;
              };
            }
          );
        };
      expected = {
        absent = [
          {
            ctor = "realize";
            target = "x";
          }
        ];
        presentUnsourced = [
          {
            ctor = "realize";
            target = "x";
          }
        ];
        presentSourced = [
          {
            ctor = "realize";
            target = "x";
          }
        ];
      };
    };

    test-sourced-function-context-keeps-reuse = {
      expr =
        let
          c = mk {
            inherit rules;
            at = [ ];
            extraRows = [
              {
                context = {
                  thimble = "x";
                  fn = n: n + 1;
                };
                sources = {
                  thimble = sx;
                  fn = st1;
                };
              }
            ];
          };
        in
        readOut (
          c.door {
            id = idFn;
            context = {
              thimble = "x";
              fn = _: throw "RECOMPUTED";
            };
            sources = {
              thimble = sx;
              fn = st1;
            };
          }
        );
      expected = [
        {
          ctor = "realize";
          target = "x:2";
        }
      ];
    };

    test-nested-sidecar-and-source-only-identity-controls = {
      expr =
        let
          cNested = mk {
            inherit rules;
            at = [ ];
            extraRows = [
              {
                context = {
                  thimble = "x";
                  tag = "t1";
                };
                sources = {
                  thimble = sx;
                  tag = st1;
                };
              }
            ];
          };
          nestedTermId =
            (builtins.head
              (cNested.door {
                id = idNested;
                context = {
                  thimble = "x";
                  tag = "t1";
                };
                sources = {
                  thimble = sx;
                  tag = st1;
                };
              }).right.output
            ).target.instantiate.id;

          bodyOpenNested = program.admit {
            name = "terminal";
            declared = [
              "thimble"
              "bobbin"
            ];
            clauses = [ base.cfg.rules.rOpenNested ];
          };
          doorOpenNull = R.mkApply {
            inherit (base.cfg) lambdas;
            cnf = cnf0;
            declared = null;
            nodeKinds = null;
            plan = {
              body = bodyOpenNested;
              at = [
                {
                  context = {
                    thimble = "x";
                  };
                  sources = {
                    thimble = sx;
                    extra = st1;
                  };
                }
              ];
            };
          };
          doorOpenNullUnplanned = R.mkApply {
            inherit (base.cfg) lambdas;
            cnf = cnf0;
            declared = null;
            nodeKinds = null;
            plan = null;
          };
          doorNk = R.mkApply {
            inherit (base.cfg) lambdas;
            cnf = cnf0;
            declared = [
              "thimble"
              "bobbin"
            ];
            nodeKinds = [ "thimble" ];
            plan = {
              body = bodyOpenNested;
              at = [
                {
                  context = {
                    thimble = "x";
                  };
                  sources = {
                    thimble = sx;
                    bobbin = sb1;
                  };
                }
              ];
            };
          };
          doorNkUnplanned = R.mkApply {
            inherit (base.cfg) lambdas;
            cnf = cnf0;
            declared = [
              "thimble"
              "bobbin"
            ];
            nodeKinds = [ "thimble" ];
            plan = null;
          };
          termId = res: (builtins.head res.right.output).target.instantiate.id;
          callOpenSrc2 = {
            id = idOpenNested;
            context = {
              thimble = "x";
            };
            sources = {
              thimble = sx;
              extra = st2;
            };
          };
          callNkSrc2 = {
            id = idOpenNested;
            context = {
              thimble = "x";
            };
            sources = {
              thimble = sx;
              bobbin = sb2;
            };
          };
        in
        {
          nestedSourced = readOut (
            cNested.door {
              id = nestedTermId;
              context = {
                thimble = "x";
                tag = "t1";
              };
              sources = {
                thimble = sx;
                tag = st1;
              };
              args = {
                name = "ok";
              };
            }
          );
          nestedUnsourced = readOut (
            cNested.door {
              id = nestedTermId;
              context = {
                thimble = "x";
                tag = "t2";
              };
              sources = {
                thimble = sx;
              };
              args = {
                name = "ok";
              };
            }
          );
          openNullSrcOnlyIdMatch =
            termId (doorOpenNull callOpenSrc2) == termId (doorOpenNullUnplanned callOpenSrc2);
          nkSrcOnlyIdMatch = termId (doorNk callNkSrc2) == termId (doorNkUnplanned callNkSrc2);
        };
      expected = {
        nestedSourced = "x:t1:ok";
        nestedUnsourced = {
          refused = "source-rebound";
        };
        openNullSrcOnlyIdMatch = true;
        nkSrcOnlyIdMatch = true;
      };
    };
  };
}
