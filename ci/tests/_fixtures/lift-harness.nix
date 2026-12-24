# THE LIFTED-CARRIER HARNESS (den-hoag-0f82s §3a): the real readers, end to end. Each module goes
# through gen-rules' per-module loader (one key per module), into gen-aspects' aspect type, then
# `instancesFor` and gen-delivery's `project`, node `igloo`. A delivered class value sets `marks` (a
# list option), so the merged list is the delivered content in delivery order. `useBit` hands the
# loader's has-lift bit (`hasLiftOf`) to the aspect type; without it the type reads the carrier
# everywhere. Shared by `../lift-carrier.nix` and `../../tests-error.nix`.
{
  genRules,
  genAspects,
  genMerge,
  genDelivery,
  useBit ? true,
  # a bit handed in place of the loader's (a planted one, for the cell showing what an omission does)
  bitOverride ? null,
  ...
}:
let
  R = genRules;
  A = genAspects;
  M = genMerge;
  Dl = genDelivery;
  # the carrier's reserved key and the bit's builder, read so a cell on a tree lacking them reads a
  # value, never an uncatchable missing attribute
  ck = A.liftCarrierKey or "__lifted";
  hasLiftOf = R.hasLiftOf or null;
  D = [
    "thimble"
    "spool"
  ];
  cnf0 = {
    nodeKinds = D;
    keySemantics = {
      nixos.category = "class";
      homeManager.category = "class";
    };
    moduleArgs = {
      config = true;
      lib = true;
      options = true;
    };
    aspectModules = [ (R.lambdasMount "lambdas") ];
  };
  gv = A.mkGuardVocab cnf0;
  load =
    n:
    R.defunctionalize {
      cnf = cnf0;
      declared = D;
      key = "p:${toString n}";
      lambdasPath = [ "lambdas" ];
      aspectPaths = [ [ "aspects" ] ];
    };
  loaded =
    mods:
    [
      (load 0 {
        aspects.root.includes = [ "main" ];
        aspects.anchorA = { };
      })
    ]
    ++ builtins.genList (n: load (n + 1) (builtins.elemAt mods n)) (builtins.length mods);
  bitOf =
    lms:
    if hasLiftOf == null then
      null
    else
      hasLiftOf {
        cnf = cnf0;
        aspectPaths = [ [ "aspects" ] ];
      } lms;
  cfgOfWith =
    raws: mods:
    let
      lms = loaded mods;
      cnfA =
        if bitOverride != null then
          cnf0 // { hasLift = bitOverride; }
        else if useBit && hasLiftOf != null then
          cnf0 // { hasLift = bitOf lms; }
        else
          cnf0;
    in
    (M.evalModuleTree { } (
      [
        { options.aspects = (A.mkAspectSchema cnfA).mkAspectOption { }; }
        {
          options.nodes = M.mkOption {
            type = M.types.attrsOf M.types.raw;
            default = { };
          };
          config.nodes.igloo.aspects = [ "root" ];
        }
        { options.lambdas = R.lambdas; }
      ]
      ++ lms
      ++ raws
    )).config;
  cfgOf = cfgOfWith [ ];
  marksOf =
    ms:
    (M.evalModuleTree { } (
      [
        {
          options.marks = M.mkOption {
            type = M.types.listOf M.types.str;
            default = [ ];
          };
        }
      ]
      ++ ms
    )).config.marks;
  src = n: "entity:${builtins.hashString "sha256" n}";
  rel =
    cnf: cfg:
    A.instancesFor cnf cfg.aspects
      {
        suppliers.${src "igloo"}.thimble = "anchorA";
        containment = { };
      }
      {
        igloo = {
          sources.thimble = src "igloo";
          members = cfg.nodes.igloo.aspects;
        };
      };
  projOfWith =
    raws: mods:
    let
      cfg = cfgOfWith raws mods;
      cnf = cnf0 // {
        ref = R.mkApply {
          lambdas = cfg.lambdas;
          cnf = cnf0;
          declared = D;
        };
      };
    in
    Dl.project {
      selectNodes = v: v.nodes;
      instances = rel cnf cfg;
    } cnf cfg;
  try =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "THROW";
  deliverWith =
    raws: k: mods:
    marksOf ((projOfWith raws mods).nodes.igloo.classes.${k} or [ ]);
  deliverK = deliverWith [ ];
  # an includes element by its description, a lifted (or authored) door node as `L`
  idOf =
    e:
    if !(builtins.isAttrs e) then
      "<${builtins.typeOf e}>"
    else if e.__guard or false then
      "L"
    else
      "${e.description or "?"}";
in
{
  inherit
    R
    A
    M
    ck
    cnf0
    gv
    load
    loaded
    bitOf
    cfgOf
    cfgOfWith
    try
    deliverK
    deliverWith
    idOf
    ;
  run = mods: try (deliverK "nixos" mods);
  runWith = raws: mods: try (deliverWith raws "nixos" mods);
  inc = mods: try (map idOf (cfgOf mods).aspects.main.includes);
  incWith = raws: mods: try (map idOf (cfgOfWith raws mods).aspects.main.includes);
  q = {
    description = "q";
    nixos.marks = [ "Q" ];
  };
  r = {
    description = "r";
    nixos.marks = [ "R" ];
  };
  clo = { thimble, ... }: { marks = [ "C" ]; };
  sta.marks = [ "S" ];
  mk = k: v: { thimble, ... }: { marks = [ "${k}${v}" ]; };
  one = inc: cls: [
    {
      aspects.main = {
        includes = inc;
        nixos = cls;
      };
    }
  ];
  two = inc: cls: [
    { aspects.main.includes = inc; }
    { aspects.main.nixos = cls; }
  ];
}
