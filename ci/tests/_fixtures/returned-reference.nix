{ genAspects, genMerge, ... }@args:
let
  m = import ./mounted.nix args;
  ref =
    name:
    genAspects.keyRef {
      origin = [ ];
      path = [ name ];
    };
  withIncludes =
    includes:
    m.framework {
      modules = [
        ({ config, ... }: {
          aspects.main.includes = includes config.aspects;
          aspects.y.description = "served";
        })
      ];
    };
  fire =
    body:
    let
      f = withIncludes (aspects: [ ({ thimble, ... }: body aspects) ]);
    in
    f.fire m.ctx (builtins.head (m.guardsIn f.r.config.aspects.main));
  functor = header: {
    __functor = _: { thimble, ... }: { description = thimble; };
    __functionArgs = header;
  };
in
{
  inherit ref fire functor;
  facts = includes: genAspects.graphFacts { } (withIncludes includes).r.config.aspects;
  unread =
    (withIncludes (
      _:
      genMerge.mkIf false [
        (functor (throw "unread include header"))
        ({ thimble, ... }: throw "unfired include body")
      ]
    )).r.config.aspects.main.includes;
}
