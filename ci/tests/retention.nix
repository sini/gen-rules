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
    modules:
    let
      f = m.framework {
        inherit modules;
        closed = true;
      };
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
  observed = builtins.mapAttrs (_: observe) {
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
    test-undeclared = {
      expr = map (e: read { entry = e; }) [
        path
        { inherit path; }
        {
          inherit path;
          retainsLifts = false;
        }
      ];
      expected = [
        legacy
        legacy
        legacy
      ];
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
