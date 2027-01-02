# A module function written at an aspect key is a definition of that aspect, so its `description` and
# a context closure's are two definitions of one option, as the `description`s of two plain sets are.
# Reading it is refused by name (`../tests-error.nix`); everything else of the aspect is served. The
# way out is to write it once, or to `mkForce` one. Each row has its twin with a plain value in the
# function's stead, and the twin of two plain sets; nixpkgs' module system gives the same answers to
# two definitions of a `str` option.
{ genMerge, lib, ... }@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (m) inner ctx;
  # `main` from two definitions, fired where the first is a context closure
  read =
    first: second:
    let
      f = m.framework {
        modules = [
          {
            key = "x";
            config.aspects.main = first;
          }
          {
            key = "y";
            config.aspects.main = second;
          }
        ];
      };
      a = f.r.config.aspects.main;
      fired = if m.isGuard a then f.fire ctx a else a;
      orThrows = v: if m.w.throws v then "THROWS" else v;
    in
    {
      description = orThrows fired.description;
      included = orThrows (map (e: (f.fire ctx e).description) fired.includes);
    };
  closure = { thimble, ... }: { description = "G-${thimble}"; };
  rows = description: {
    function = read closure ({ config, ... }: description // { includes = [ inner ]; });
    plain = read closure (description // { includes = [ inner ]; });
    sets = read { description = "G-x"; } (description // { includes = [ inner ]; });
  };
  all = v: {
    function = v;
    plain = v;
    sets = v;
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
      expected = all (served "THROWS");
    };
    test-one-forced-description-is-served = {
      expr = rows { description = genMerge.mkForce "Y"; };
      expected = all (served "Y");
    };
    test-a-description-written-once-is-served = {
      expr = rows { };
      expected = all (served "G-x");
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
