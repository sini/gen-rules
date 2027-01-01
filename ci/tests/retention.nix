{ genMerge, lib, ... }@args:
let
  m = import ./_fixtures/mounted.nix args;
  define = key: value: {
    inherit key;
    config.aspects.main = value;
  };
  own.nixos = { bobbin, ... }: { marks = [ "C-${bobbin}" ]; };
  second.nixos = { bobbin, ... }: { marks = [ "D-${bobbin}" ]; };
  static.nixos.marks = [ "C-b" ];
  q.nixos.marks = [ "Q" ];
  force.includes = genMerge.mkForce [ q ];
  weak.includes = genMerge.mkDefault [ q ];
  # Feed the same fired classes to both module engines.
  observe =
    args:
    let
      f = m.framework (args // { closed = true; });
      collect =
        node:
        if m.isGuard node then
          collect (f.fire m.ctx node)
        else
          (if (node.nixos or null) == null then [ ] else [ node.nixos ])
          ++ builtins.concatMap collect (node.includes or [ ]);
      classes = collect f.r.config.aspects.main;
      declaration = api: {
        options.marks = api.mkOption {
          type = api.types.listOf api.types.str;
          default = [ ];
        };
      };
    in
    {
      gen = (genMerge.evalModuleTree { } ([ (declaration genMerge) ] ++ classes)).config.marks;
      native = (lib.evalModules { modules = [ (declaration lib) ] ++ classes; }).config.marks;
    };
  both = marks: {
    gen = marks;
    native = marks;
  };
  parent = {
    moduleSame = both [ "Q" ];
    moduleSameWeak = both [ "C-b" ];
    moduleMulti = both [ "Q" ];
    moduleStaticForce = both [ "Q" ];
    moduleStaticWeak = both [ "C-b" ];
  };
  current = parent // {
    moduleSame = both [
      "Q"
      "C-b"
    ];
    moduleSameWeak = both [
      "Q"
      "C-b"
    ];
    moduleMulti = both [
      "Q"
      "D-b"
    ];
  };
  # Placement across module definitions is still owed. Make the exact outstanding
  # answers explicit so a different partial answer cannot pass.
  required = current // {
    moduleMulti = both [
      "Q"
      "D-b"
      "C-b"
    ];
    moduleStaticForce = both [
      "Q"
      "C-b"
    ];
    moduleStaticWeak = both [
      "Q"
      "C-b"
    ];
  };
  fromModule = value: define "a" ({ pkgs, ... }: value);
  observed = builtins.mapAttrs (_: modules: observe { inherit modules; }) {
    moduleSame = [ (fromModule (own // force)) ];
    moduleSameWeak = [ (fromModule (own // weak)) ];
    moduleMulti = [
      (fromModule own)
      (define "b" second)
      (define "c" force)
    ];
    moduleStaticForce = [
      (fromModule static)
      (define "b" force)
    ];
    moduleStaticWeak = [
      (fromModule static)
      (define "b" weak)
    ];
  };
  read = import ./_fixtures/retention.nix args;
  path = [ "aspects" ];
  entry = {
    inherit path;
    retainsLifts = true;
  };
  legacy = {
    typed = 1;
    rawKind = "merge";
    rawTagged = false;
    rawPlain = 2;
  };
  kept = legacy // {
    typed = if genMerge ? liftedMerge then 2 else 1;
  };
in
{
  flake.tests.retention = {
    # The independent b survives. Placement of a across definitions is still missing,
    # as both static controls demonstrate.
    test-module-selection = {
      expr = observed;
      expected = if genMerge ? liftedMerge then current else parent;
    };
    test-placement-still-owed = {
      expr = builtins.filter (n: observed.${n} != required.${n}) (builtins.attrNames required);
      expected =
        if genMerge ? liftedMerge then
          [
            "moduleMulti"
            "moduleStaticForce"
            "moduleStaticWeak"
          ]
        else
          builtins.attrNames required;
    };
    test-mixed = {
      expr = map read [
        { inherit entry; }
        {
          inherit entry;
          reverse = true;
        }
        {
          inherit entry;
          wrap = true;
        }
        {
          inherit entry;
          poison = true;
        }
      ];
      expected = builtins.genList (_: kept) 4;
    };
    test-defaults = {
      expr = map (e: read { entry = e; }) [
        path
        { inherit path; }
        {
          inherit path;
          retainsLifts = false;
        }
      ];
      expected = [
        kept
        kept
        legacy
      ];
    };
    test-default-forced-and-weak-list = {
      expr =
        map
          (
            aspectPath:
            map
              (
                list:
                observe {
                  inherit aspectPath;
                  modules = [
                    (define "a" own)
                    (define "b" list)
                  ];
                }
              )
              [
                force
                weak
              ]
          )
          [
            path
            { inherit path; }
          ];
      expected = builtins.genList (_: [
        (both [
          "Q"
          "C-b"
        ])
        (both [
          "Q"
          "C-b"
        ])
      ]) 2;
    };
    test-default-in-module-result = {
      expr =
        map
          (
            aspectPath:
            observe {
              inherit aspectPath;
              modules = [
                (fromModule (own // force))
                { config.aspects.unread = throw "unrelated typed aspect forced"; }
              ];
            }
          )
          [
            path
            { inherit path; }
          ];
      expected = builtins.genList (
        _:
        both [
          "Q"
          "C-b"
        ]
      ) 2;
    };
    test-weak = {
      expr = read {
        inherit entry;
        weak = true;
      };
      expected = kept;
    };
  };
}
