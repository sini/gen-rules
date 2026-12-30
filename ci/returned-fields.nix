{
  gen,
  den,
  lib,
}:
let
  world = import ./tests/_fixtures/world.nix {
    genRules = gen.rules;
    genAlgebra = gen.algebra;
    genIdentity = gen.identity;
    genAspects = gen.aspects;
    genProgram = gen.program;
    genMerge = gen.merge;
  };
  fw = f: world.framework { modules = [ { fw.aspects.g = f; } ]; };
  fire = f: world.fire1 (fw f) "g";
  door =
    f:
    let
      w = fw f;
    in
    w.door {
      id = (w.node "g").body.id;
      context = world.ctx;
      sources = world.srcs;
    };
  denPart =
    f:
    let
      tree = lib.evalModules {
        specialArgs.inputs = {
          inherit den;
          self = { };
          nixpkgs = {
            inherit lib;
            legacyPackages = { };
          };
        };
        modules = [
          den.flakeModule
          ({ den, ... }: {
            den.aspects.g = f;
            den.hosts.x86_64-linux.h1.instantiate =
              args:
              lib.evalModules {
                modules = args.modules ++ [
                  {
                    config._module.freeformType = lib.types.lazyAttrsOf lib.types.anything;
                    config._module.args.pkgs = { };
                  }
                ];
              };
            den.aspects.h1.nixos._module.args.raw = den.aspects.g;
          })
        ];
      };
      raw = tree.config.flake.nixosConfigurations.h1._module.args.raw;
    in
    builtins.head (raw { host.name = "h1"; }).includes;
  witness =
    engine: shape: read:
    let
      bad = throw "result-demand-${shape}";
      good.description = "kept";
      inner = result: if engine == "den" then ({ host, ... }: result) else ({ thimble, ... }: result);
      result =
        good
        // {
          root = {
            sub = inner good;
            inherit bad;
          };
          deep = {
            sub = inner {
              child = good // {
                inherit bad;
              };
            };
          };
          include = {
            includes = [ (good // { inherit bad; }) ];
          };
          class = {
            nixos = bad;
          };
          disabled = {
            nixos = lib.mkIf read { seen = bad; };
          };
          whole = {
            nixos = lib.mkIf read bad;
          };
        }
        .${shape};
      ctx.host.name = "h1";
      v = if engine == "den" then denPart (inner result) ctx else fire (inner result);
      sub = if engine == "den" then v.sub ctx else v.sub;
      target =
        if shape == "deep" then
          sub.child
        else if shape == "include" then
          builtins.head v.includes
        else
          v;
    in
    if
      builtins.elem shape [
        "disabled"
        "whole"
      ]
    then
      (lib.evalModules {
        modules = [
          { options.seen = lib.mkOption { default = "kept"; }; }
          v.nixos
        ];
      }).config.seen
    else if read then
      (if shape == "class" then v.nixos else target.bad)
    else if shape == "root" then
      sub.description
    else
      target.description;
  pair =
    name: expr: expected:
    lib.nameValuePair name { inherit expr expected; };
  inspect =
    result:
    let
      f = { thimble, ... }: result;
      out = (door f).right;
      ids = builtins.attrNames out.scope;
    in
    {
      names = builtins.attrNames result;
      positions = map (id: (builtins.fromJSON id).nested.position) ids;
      reads = map (id: (builtins.fromJSON id).nested.reads) ids;
      includes = builtins.length (out.output.includes or [ ]);
    };
  key = x: {
    description = "kept";
    sibling = x;
  };
  class = x: {
    description = "kept";
    nixos = x;
  };
  empty = {
    positions = [ ];
    reads = [ ];
    includes = 0;
  };
  atKey = empty // {
    names = [
      "description"
      "sibling"
    ];
  };
  atClass = empty // {
    names = [
      "description"
      "nixos"
    ];
  };
in
builtins.listToAttrs (
  lib.concatMap
    (
      engine:
      lib.concatMap
        (
          shape:
          map
            (
              read:
              pair (engine + "-" + shape + (if read then "-read" else "-unread")) (witness engine shape read) (
                if read || shape == "whole" then { error = "result-demand-${shape}"; } else "kept"
              )
            )
            [
              false
              true
            ]
        )
        [
          "root"
          "deep"
          "include"
          "class"
          "disabled"
          "whole"
        ]
    )
    [
      "den"
      "gen"
    ]
  ++ [
    (pair "data" (inspect (key { })) atKey)
    (pair "closure" (inspect (key ({ spool, ... }: { description = spool; }))) (
      atKey
      // {
        positions = [ [ "sibling" ] ];
        reads = [ [ "spool" ] ];
      }
    ))
    (pair "other-formal" (inspect (key ({ bobbin, ... }: { description = bobbin; }))) (
      atKey
      // {
        positions = [ [ "sibling" ] ];
        reads = [ [ "bobbin" ] ];
      }
    ))
    (pair "fired"
      (fire ({ thimble, ... }: key ({ spool, ... }: { description = spool; }))).sibling.description
      "s"
    )
    (pair "class-data" (inspect (class { })) atClass)
    (pair "include-child"
      (fire (
        { thimble, ... }: {
          includes = [ { sibling = { spool, ... }: { description = spool; }; } ];
        }
      )).includes
      [ { sibling.description = "s"; } ]
    )
    (pair "invalid-result" (door ({ thimble, ... }: key { __functor = _: _: { }; })).left.code
      "guard-codomain"
    )
    (pair "class-lift" (inspect (class ({ spool, ... }: { mark = spool; }))) (
      atClass
      // {
        positions = [
          [
            "includes"
            0
          ]
        ];
        reads = [ [ "spool" ] ];
        includes = 1;
      }
    ))
  ]
)
