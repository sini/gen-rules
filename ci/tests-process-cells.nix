# THE PER-PROCESS COST CELLS (den-hoag-0f82s T3). Each cell is one evaluation in its own process, read by
# `tests-process.nix` through the evaluator's statistics (thunks and `gc.totalBytes`). The libraries are
# reconstructed from their own sources with explicit arguments, so the runner can hand any revision's
# sources (this tree's, or main's when the costs are measured against it).
#
# Every workload loads `n` aspects through gen-rules' per-module loader into gen-aspects' aspect type,
# with the loader's has-lift bit, and reads them; the value is what was read, so a cell that reads
# nothing cannot pass:
#   free      each aspect `{ includes = [ q ]; }`, its `includes` length read
#   static    each beside a static class value, `nixos.marks = [ "S" ]`
#   liftE     each beside a lifted class-key closure, every `includes` element rendered
#   freeM     `free` split over `m` loader modules (the bit's cost must not grow with `m`)
#   cliff     `free` with one top-level module function in the load (the bit answers `true` everywhere)
#   listHeld  one aspect holding `n` inline aspects in its `includes`, each inline one's `includes` read
{
  arm,
  rulesSrc,
  aspectsSrc,
  mergeSrc,
  schemaSrc,
  preludeSrc,
  identitySrc,
  algebraSrc,
  graphSrc,
  typesSrc,
  memoSrc,
  scopeSrc,
  programSrc,
  n ? "0",
  m ? "1",
}:
let
  N = builtins.fromJSON n;
  Mods = builtins.fromJSON m;
  prelude = import "${preludeSrc}/lib";
  identity = import "${identitySrc}/lib";
  algebra = import "${algebraSrc}/lib";
  graph = import "${graphSrc}/lib" { inherit prelude; };
  scope = import "${scopeSrc}/lib" {
    inherit
      algebra
      graph
      identity
      prelude
      ;
  };
  merge = import "${mergeSrc}/lib" {
    inherit prelude scope;
    types = import "${typesSrc}/lib" { inherit algebra identity prelude; };
    memo = import "${memoSrc}/lib" { inherit graph prelude; };
  };
  schema = import "${schemaSrc}/lib" {
    inherit
      prelude
      algebra
      identity
      graph
      merge
      ;
  };
  aspects = import "${aspectsSrc}/lib" {
    inherit
      prelude
      identity
      algebra
      merge
      schema
      ;
  };
  program = import "${programSrc}/lib" {
    inherit
      prelude
      scope
      algebra
      identity
      ;
  };
  R = import "${rulesSrc}/lib" {
    inherit
      algebra
      identity
      aspects
      program
      merge
      prelude
      ;
  };
  D = [
    "thimble"
    "spool"
  ];
  cnf0 = {
    nodeKinds = D;
    keySemantics.nixos.category = "class";
    moduleArgs = {
      config = true;
      lib = true;
      options = true;
    };
    aspectModules = [ (R.lambdasMount "lambdas") ];
  };
  load =
    i:
    R.defunctionalize {
      cnf = cnf0;
      declared = D;
      key = "c:${toString i}";
      lambdasPath = [ "lambdas" ];
      aspectPaths = [ [ "aspects" ] ];
    };
  cfgOf =
    mods:
    let
      lms = builtins.genList (i: load i (builtins.elemAt mods i)) (builtins.length mods);
      # main has no bit; a tree that has one hands it in
      cnfA =
        if R ? hasLiftOf then
          cnf0
          // {
            hasLift = R.hasLiftOf {
              cnf = cnf0;
              aspectPaths = [ [ "aspects" ] ];
            } lms;
          }
        else
          cnf0;
    in
    (merge.evalModuleTree { } (
      [
        { options.aspects = (aspects.mkAspectSchema cnfA).mkAspectOption { }; }
        { options.lambdas = R.lambdas; }
      ]
      ++ lms
    )).config;
  q.description = "q";
  names = builtins.genList (j: "a${toString j}") N;
  bodyOf =
    w:
    if w == "static" then
      {
        includes = [ q ];
        nixos.marks = [ "S" ];
      }
    else if w == "liftE" then
      {
        includes = [ q ];
        nixos = { thimble, ... }: { marks = [ "C" ]; };
      }
    else
      { includes = [ q ]; };
  # the `n` aspects split into `k` contiguous modules, aspect `j` in module `j * k / n` (the fixture's
  # own cost is the same on every arm, so a comparison against main cancels it)
  split =
    k: w:
    builtins.genList (i: {
      aspects = builtins.listToAttrs (
        map (j: {
          name = "a${toString j}";
          value = bodyOf w;
        }) (builtins.filter (j: j * k / N == i) (builtins.genList (j: j) N))
      );
    }) k;
  lengths = cfg: builtins.foldl' (acc: x: acc + builtins.length cfg.aspects.${x}.includes) 0 names;
  render =
    e: if e.__guard or false then builtins.toJSON (e.meta.loc or null) else e.description or "?";
  cells = {
    free = lengths (cfgOf (split 1 "free"));
    static = lengths (cfgOf (split 1 "static"));
    liftE =
      let
        cfg = cfgOf (split 1 "liftE");
      in
      builtins.foldl' (
        acc: x:
        acc + builtins.stringLength (builtins.concatStringsSep "," (map render cfg.aspects.${x}.includes))
      ) 0 names;
    freeM = lengths (cfgOf (split Mods "free"));
    cliff = lengths (cfgOf (split 1 "free" ++ [ ({ config, ... }: { }) ]));
    listHeld =
      let
        cfg = cfgOf [
          {
            aspects.main.includes = map (x: {
              description = x;
              includes = [ q ];
            }) names;
          }
        ];
      in
      builtins.foldl' (acc: e: acc + builtins.length e.includes) 0 cfg.aspects.main.includes;
  };
in
cells.${arm}
