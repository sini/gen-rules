# TWO ASPECTS GIVEN ONE FINISHED ASPECT share its unnamed part, declaration and id. Where the class of one of them
# throws, that one refuses whoever reaches it, and the other is served: its include list cannot be read, so the part is
# one declaration's. RED where the loader's own reading leaves that list readable beside the throw: the two sites
# then render one id, and the whole tree is refused.
{ genAspects, genMerge, ... }@args:
let
  inherit (import ./_fixtures/mounted.nix args) framework;
  # the aspect both are given, from a tree of its own
  shared =
    (framework {
      modules = [
        {
          aspects.shared.includes = [
            {
              nixos.marker = "h";
              includes = [ "a" ];
            }
          ];
        }
      ];
    }).r.config.aspects.shared;
  answers =
    x:
    let
      t = builtins.tryEval (builtins.deepSeq x x);
    in
    if t.success then t.value else "REFUSED";
  read =
    aspects:
    let
      f = framework {
        modules = [
          {
            aspects = {
              a.nixos.marker = "a";
            }
            // aspects;
          }
        ];
      };
      facts = genAspects.graphFacts f.cnf f.r.config.aspects;
      sites = name: map (s: map (i: i.target) s.sites) facts.includeSitesOf.${name};
    in
    {
      good = answers (sites "good");
      other = answers (sites "a");
      broken = answers (sites (if aspects ? early then "early" else "late"));
    };
  expected = {
    good = [ [ "a" ] ];
    other = [ ];
    broken = "REFUSED";
  };
in
{
  flake.tests.shared-part-beside-a-throw.test-the-other-holder-is-served = {
    expr = {
      before = read {
        early = shared // {
          nixos = throw "class";
        };
        good = shared;
      };
      after = read {
        good = shared;
        late = shared // {
          nixos = throw "class";
        };
      };
      condition = read {
        early = shared // {
          nixos = genMerge.mkForce (throw "class");
        };
        good = shared;
      };
    };
    expected = {
      before = expected;
      after = expected;
      condition = expected;
    };
  };
}
