# A framework over a door rule set whose contract declares TERMINAL SLOTS: the loader over
# `fw.rules`, the door over the merged table (with the plan, or without), and the firing the plan
# names. `thimble` plays the coordinate a terminal is realised per; `realize` is gen-program's
# constructor whose `target` holds the slot.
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
  w = import ./world.nix args;
  inherit (w)
    R
    D
    merge
    program
    cnfOf
    src
    ;
  cnf0 = cnfOf D;
  sInst = {
    ctor = "realize";
    at = [
      "target"
      "instantiate"
    ];
  };
  sFin = {
    ctor = "realize";
    at = [
      "target"
      "finalize"
    ];
  };
  thimbles = [
    "x"
    "y"
  ];

  # One composition. `planned = false` is the same door with no plan: every terminal unplanned.
  mk =
    {
      rules,
      terminals ? [ sInst ],
      emits ? [ "instantiate" ],
      at ? thimbles,
      extraRows ? [ ],
      unplanned ? [ ],
      planned ? true,
      sourceOf ? src,
    }:
    let
      contract = {
        inherit emits terminals;
        binds = [ ];
        suppresses = [ ];
      };
      load = R.defunctionalize {
        cnf = cnf0;
        declared = D;
        key = "terminal";
        lambdasPath = [
          "fw"
          "lambdas"
        ];
        aspectPaths = [
          {
            path = [
              "fw"
              "aspects"
            ];
            retainsLifts = false;
          }
        ];
        rulePaths = [
          {
            path = [
              "fw"
              "rules"
            ];
            inherit contract;
          }
        ];
      };
      decls = {
        options.fw.aspects = merge.mkOption {
          type = merge.lazyAttrsOf merge.raw;
          default = { };
        };
        options.fw.rules = merge.mkOption {
          type = merge.lazyAttrsOf merge.raw;
          default = { };
        };
        options.fw.lambdas = R.lambdas;
      };
      cfg =
        (merge.evalModuleTree { } [
          decls
          (load { fw.rules = rules; })
        ]).config.fw;
      body = program.admit {
        name = "terminal";
        declared = D;
        clauses = map (n: cfg.rules.${n}) (builtins.attrNames cfg.rules);
      };
      rowOf = t: {
        context.thimble = t;
        sources.thimble = sourceOf t;
      };
      # THE ONE PLAN: the value the framework fires and the planned door indexes
      plan = {
        inherit body;
        at = map rowOf at ++ extraRows;
      };
      door = R.mkApply (
        {
          lambdas = cfg.lambdas;
          cnf = cnf0;
          declared = D;
        }
        // (if planned then { inherit plan; } else { })
      );
      fireRow =
        f:
        program.groundInstances {
          inherit door;
          inherit (f) sources;
        } f.context body;
      fire = t: fireRow (rowOf t);
      realized =
        t:
        let
          x = fire t;
        in
        if builtins.isList x then
          builtins.filter (d: d.ctor == "realize") x
        else
          throw "fire ${t}: ${x.code or (builtins.toJSON x)}";
      # every realised declaration of every fired thimble, planned then ad hoc
      kept = builtins.concatMap (t: map (d: { inherit t d; }) (realized t)) (at ++ unplanned);
      # the terminal: the slot's id applied with the terminal's own `args`, at `t`'s context
      terminalAt =
        x: t: args:
        door {
          id = x.d.target.instantiate.id;
          context.thimble = t;
          sources.thimble = sourceOf t;
          inherit args;
        };
      read = res: if res ? left then { refused = res.left.code; } else res.right.output;
      apply = x: args: read (terminalAt x x.t args);
      # the terminal at hand-written sources (the source cases)
      applyWith =
        x: sources: args:
        read (door {
          id = x.d.target.instantiate.id;
          context.thimble = x.t;
          inherit sources args;
        });
    in
    {
      inherit
        cfg
        door
        body
        fire
        fireRow
        rowOf
        kept
        terminalAt
        apply
        applyWith
        ;
      # the kept declaration whose target is named `n` at thimble `t`
      at = t: n: builtins.head (builtins.filter (x: x.t == t && (x.d.target.name or null) == n) kept);
    };
  realize = target: {
    ctor = "realize";
    inherit target;
  };
  fnCount =
    v:
    if builtins.isFunction v then
      1
    else if builtins.isAttrs v then
      builtins.foldl' (a: n: a + fnCount v.${n}) 0 (builtins.attrNames v)
    else if builtins.isList v then
      builtins.foldl' (a: x: a + fnCount x) 0 v
    else
      0;
  forces = v: (builtins.tryEval (builtins.deepSeq v v)).success;
in
{
  inherit
    mk
    sInst
    sFin
    thimbles
    realize
    fnCount
    forces
    src
    ;
  noArgs.modules = [ ];
}
