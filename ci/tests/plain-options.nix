# An option of an aspect whose declared type holds no aspect (gen-aspects' `plainOptions`) is not searched for
# closures. What is written there is for the type to judge, where the option is read: a text that aborts ends
# nobody else's evaluation, and nothing could catch it if the loader opened it.
{ genAspects, genMerge, ... }@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (genMerge)
    mkForce
    mkIf
    mkMerge
    types
    ;
  X = abort "a text that nobody reads";
  B = {
    nixos.marker = "B";
  };
  closure = { thimble, ... }: "text-${thimble}";
  option = type: [
    {
      options.tier = genMerge.mkOption {
        inherit type;
        default = null;
      };
    }
  ];
  text = types.nullOr types.str;
  of =
    type: loaded: defs:
    m.framework {
      inherit loaded;
      extra = option type;
      modules = [
        {
          key = "m";
          config.aspects.other = { };
        }
      ]
      ++ builtins.genList (i: {
        key = "m${toString i}";
        config.aspects.main = builtins.elemAt defs i;
      }) (builtins.length defs);
    };
  # what a host that uses the aspect is given, the graph for all, and the records of the loader
  read =
    type: loaded: defs:
    let
      f = of type loaded defs;
      a = f.r.config.aspects;
      v = {
        marker = m.classMarker a.main.nixos;
        includes = builtins.length a.main.includes;
        nodes =
          builtins.filter (n: builtins.substring 0 4 n == "main")
            (genAspects.graphFacts f.cnf a).nodes;
        registered = builtins.length (m.registered f.r.config.lambdas);
      };
      t = builtins.tryEval (builtins.deepSeq v v);
    in
    if t.success then t.value else "REFUSED";
  both =
    type: defs:
    let
      on = read type true defs;
    in
    if on == read type false defs then
      on
    else
      {
        loaded = on;
        unloaded = read type false defs;
      };
  told = loaded: defs: !(builtins.tryEval (of text loaded defs).r.config.aspects.main.tier).success;
  fn = body: { lib, ... }: body;
  counted = r: if r == "REFUSED" then r else r // { nodes = builtins.length r.nodes; };
  inList = [
    B
    (fn { includes = [ { tier = X; } ]; })
  ];
  plain = {
    marker = "B";
    includes = 0;
    nodes = [ "main" ];
    registered = 0;
  };
  # each place where the loader meets the keys of an aspect, with `v` at the option
  places = v: {
    function = [
      B
      (fn { tier = v; })
    ];
    functionAlone = [ (fn (B // { tier = v; })) ];
    set = [ (B // { tier = v; }) ];
    underACondition = [
      B
      (fn (mkIf true { tier = v; }))
    ];
    underAnOverride = [
      B
      (fn (mkForce {
        tier = v;
      }))
    ];
    inAMerge = [
      B
      (fn (mkMerge [ { tier = v; } ]))
    ];
    besideImports = [
      (fn {
        imports = [ B ];
        tier = v;
      })
    ];
    inWhatIsImported = [
      B
      (fn { imports = [ { tier = v; } ]; })
    ];
  };
in
{
  flake.tests.plain-options = {
    test-a-text-that-nobody-reads-is-not-opened = {
      expr = builtins.mapAttrs (_: both text) (places X);
      expected = builtins.mapAttrs (_: _: plain) (places X);
    };

    test-nor-below-the-aspect-or-in-its-list = {
      expr = {
        nested = both text [
          B
          (fn { sub.tier = X; })
        ];
        # an element is named by where it was written, which the loader moves
        element = map (loaded: (counted (read text loaded inList))) [
          true
          false
        ];
      };
      expected = {
        nested = plain // {
          nodes = [
            "main"
            "main/sub"
          ];
        };
        element = builtins.genList (_: {
          marker = "B";
          includes = 1;
          nodes = 2;
          registered = 0;
        }) 2;
      };
    };

    # A function there is no closure of the aspect. It is served as every wrong text is, until somebody reads it.
    test-a-function-there-is-refused-to-who-reads-it = {
      expr = builtins.mapAttrs (_: defs: {
        read = both text defs;
        told = told true defs && told false defs;
      }) (places closure);
      expected = builtins.mapAttrs (_: _: {
        read = plain;
        told = true;
      }) (places closure);
    };

    test-a-right-text-is-read = {
      expr = builtins.mapAttrs (_: defs: (of text true defs).r.config.aspects.main.tier) (places "a");
      expected = builtins.mapAttrs (_: _: "a") (places "a");
    };

    # An option that may hold an aspect is searched as an undeclared key is.
    test-an-option-that-may-hold-an-aspect-is-searched = {
      expr =
        let
          at = type: key: (read type true [ (B // { ${key} = { thimble, ... }: { }; }) ]).registered;
          beside =
            type: key:
            read type true [
              (fn {
                imports = [ B ];
                ${key} = { thimble, ... }: { };
              })
            ];
        in
        {
          raw = at types.raw "tier";
          undeclared = at text "sub";
          rawBesideImports = beside types.raw "tier";
          undeclaredBesideImports = beside text "sub";
        };
      expected = {
        raw = 1;
        undeclared = 1;
        rawBesideImports = "REFUSED";
        undeclaredBesideImports = "REFUSED";
      };
    };
  };
}
