# A module function written at an aspect key is a definition of that aspect, so its `description` and
# a context closure's are two definitions of one option. Reading it is refused by name
# (`../tests-error.nix`); everything else of the aspect is served. The way out is to write it once,
# or to `mkForce` one. Each row has its twin with a plain value in the function's stead, and
# nixpkgs' module system gives the same answers to two definitions of a `str` option.
{ genMerge, lib, ... }@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (m) inner ctx;
  x = {
    key = "x";
    config.aspects.main = { thimble, ... }: { description = "G-${thimble}"; };
  };
  read =
    y:
    let
      f = m.framework {
        modules = [
          x
          {
            key = "y";
            config.aspects.main = y;
          }
        ];
      };
      fired = f.fire ctx f.r.config.aspects.main;
      orThrows = v: if m.w.throws v then "THROWS" else v;
    in
    {
      description = orThrows fired.description;
      included = orThrows (map (e: (f.fire ctx e).description) fired.includes);
    };
  rows = description: {
    function = read ({ config, ... }: description // { includes = [ inner ]; });
    plain = read (description // { includes = [ inner ]; });
  };
  both = v: {
    function = v;
    plain = v;
  };
  served = description: {
    inherit description;
    included = [ "T-x" ];
  };
  native =
    y:
    let
      c =
        (lib.evalModules {
          modules = [
            {
              options.description = lib.mkOption { type = lib.types.str; };
              options.other = lib.mkOption { type = lib.types.str; };
            }
            {
              description = "G-x";
              other = "served";
            }
            { description = y; }
          ];
        }).config;
    in
    {
      description = if m.w.throws c.description then "THROWS" else c.description;
      inherit (c) other;
    };
in
{
  flake.tests.module-fn-description = {
    test-two-descriptions-are-refused-only-where-read = {
      expr = rows { description = "Y"; };
      expected = both (served "THROWS");
    };
    test-one-forced-description-is-served = {
      expr = rows { description = genMerge.mkForce "Y"; };
      expected = both (served "Y");
    };
    test-a-description-written-once-is-served = {
      expr = rows { };
      expected = both (served "G-x");
    };
    test-nixpkgs-gives-the-same-answers = {
      expr = {
        differ = native "Y";
        forced = native (lib.mkForce "Y");
      };
      expected = {
        differ = {
          description = "THROWS";
          other = "served";
        };
        forced = {
          description = "Y";
          other = "served";
        };
      };
    };
  };
}
