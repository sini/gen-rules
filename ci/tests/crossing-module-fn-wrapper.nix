# A module function written with lib.setFunctionArgs matches its plain-lambda spelling across
# aspect positions (alone, among plain definitions, beside a guard, beside both) and when
# nested inside a door output's module function.
{
  genMerge,
  lib,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (m) ctx inner;
  body = config: {
    description = "F";
    nixos.marks = [ "fn" ];
    includes = [ inner ];
    sub.nixos.marks = [ "sub" ];
  };
  plainSpelling = { config, ... }: body config;
  published = lib.setFunctionArgs (a: body a.config) { config = false; };
  plain = {
    nixos.marks = [ "plain" ];
    includes = [ { description = "P"; } ];
  };
  guard =
    { thimble, ... }:
    {
      nixos.marks = [ "G-${thimble}" ];
    };
  sorted = builtins.sort builtins.lessThan;
  marksOf =
    api: eval: classes:
    sorted
      (eval (
        [
          {
            options.marks = api.mkOption {
              type = api.types.listOf api.types.str;
              default = [ ];
            };
          }
        ]
        ++ classes
      )).config.marks;
  read =
    defs:
    let
      f = m.framework {
        modules = builtins.genList (i: {
          key = "k${toString i}";
          config.aspects.main = builtins.elemAt defs i;
        }) (builtins.length defs);
      };
      collect =
        n:
        if m.isGuard n then
          collect (f.fire ctx n)
        else
          [ n ] ++ builtins.concatMap collect (n.includes or [ ]);
      nodes = collect f.r.config.aspects.main;
      classes = builtins.concatMap (n: if (n.nixos or null) == null then [ ] else [ n.nixos ]) nodes;
    in
    {
      registrations = builtins.length (m.registered f.r.config.lambdas);
      description = (builtins.head nodes).description or "?";
      included = sorted (map (n: n.description or "?") (builtins.tail nodes));
      gen = marksOf genMerge (ms: genMerge.evalModuleTree { } ms) classes;
      native = marksOf lib (ms: lib.evalModules { modules = ms; }) classes;
    };
  nixpkgs =
    defs:
    let
      c =
        (lib.evalModules {
          modules = [
            {
              options.main = lib.mkOption {
                type = lib.types.submoduleWith {
                  shorthandOnlyDefinesConfig = false;
                  modules = [
                    {
                      freeformType = lib.types.lazyAttrsOf lib.types.anything;
                      options.description = lib.mkOption {
                        type = lib.types.str;
                        default = "Aspect main";
                      };
                      options.includes = lib.mkOption {
                        type = lib.types.listOf lib.types.raw;
                        default = [ ];
                      };
                      options.nixos = lib.mkOption {
                        type = lib.types.deferredModule;
                        default = { };
                      };
                    }
                  ];
                };
              };
            }
          ]
          ++ map (d: { main = d; }) defs;
        }).config.main;
    in
    {
      description = c.description;
      includes = builtins.length c.includes;
      marks = marksOf lib (ms: lib.evalModules { modules = ms; }) [ c.nixos ];
    };
  positions = {
    alone = fn: [ fn ];
    amongPlain = fn: [
      plain
      fn
    ];
    besideGuard = fn: [
      guard
      fn
    ];
    guardAndPlain = fn: [
      guard
      plain
      fn
    ];
  };
  nestedDoor =
    fn:
    let
      f = m.framework {
        modules = [
          {
            aspects.main.includes = [
              (
                { thimble, ... }:
                { config, ... }:
                {
                  includes = [ fn ];
                }
              )
            ];
          }
        ];
      };
      fired = f.fire ctx (builtins.head (m.guardsIn f.r.config.aspects.main));
      cnf0 = {
        nodeKinds = null;
        keySemantics.nixos.category = "class";
        inherit (m.w) moduleArgs;
        aspectModules = [ (m.w.R.lambdasMount "lambdas") ];
      };
      schema = m.w.aspects.mkAspectSchema cnf0;
      p =
        (m.w.merge.evalModuleTree { } [
          { options.schema = schema.schemaOption; }
          (schema.mkAspectModule { })
          { config.aspects.probe = fired; }
        ]).config.aspects.probe;
      collect = n: [ n ] ++ builtins.concatMap collect (n.includes or [ ]);
      nodes = collect p;
      classes = builtins.concatMap (n: if (n.nixos or null) == null then [ ] else [ n.nixos ]) nodes;
    in
    {
      included = sorted (map (n: n.description or "?") (builtins.tail nodes));
      gen = marksOf genMerge (ms: genMerge.evalModuleTree { } ms) classes;
    };
in
{
  flake.tests.crossing-module-fn-wrapper = {
    test-published-matches-plain-across-all-four-positions = {
      expr = builtins.mapAttrs (_: p: read (p published) == read (p plainSpelling)) positions;
      expected = {
        alone = true;
        amongPlain = true;
        besideGuard = true;
        guardAndPlain = true;
      };
    };
    test-published-matches-nixpkgs-alone-and-among-plain = {
      expr = {
        alone = nixpkgs [ published ] == nixpkgs [ plainSpelling ];
        amongPlain =
          nixpkgs [
            plain
            published
          ] == nixpkgs [
            plain
            plainSpelling
          ];
      };
      expected = {
        alone = true;
        amongPlain = true;
      };
    };
    test-published-wrapper-nested-in-door-module-fn =
      let
        bodyNoClosure = {
          description = "F";
          nixos.marks = [ "fn" ];
        };
        plainNoClosure = { config, ... }: bodyNoClosure;
        publishedNoClosure = lib.setFunctionArgs (_: bodyNoClosure) { config = false; };
      in
      {
        expr = nestedDoor publishedNoClosure == nestedDoor plainNoClosure;
        expected = true;
      };
  };
}
