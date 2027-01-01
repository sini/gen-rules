{ genMerge, ... }@args:
let
  inherit (import ./_fixtures/mounted.nix args) framework;
  read =
    wrap:
    let
      loaded = framework {
        modules = [
          ({ config, ... }: {
            aspects.thread.description = "thread";
            aspects.kit.includes = [
              (wrap (
                config.aspects.thread
                // {
                  description = "edited";
                  nixos = throw "an unrelated class was inspected";
                }
              ))
            ];
          })
        ];
      };
      item = builtins.head loaded.r.config.aspects.kit.includes;
    in
    [
      item.description
      (builtins.length item.includes)
    ];
in
{
  flake.tests.typed-includes.test-a-reference-keeps-its-written-fields-without-reopening-its-classes = {
    expr = map read [
      (v: v)
      (genMerge.mkIf true)
      genMerge.mkForce
      (v: genMerge.mkMerge [ v ])
    ];
    expected = builtins.genList (_: [
      "edited"
      0
    ]) 4;
  };
}
