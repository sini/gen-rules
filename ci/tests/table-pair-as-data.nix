# TWO RECORDS THAT DIFFER UNDER ONE IDENTIFIER IN ONE ASPECT'S TABLE. The door refuses them as data, `left`, so a caller can
# read the refusal, and the rest of the table stays readable. RED (the table refusing the pair as it merges): every read
# of it throws.
{ genMerge, ... }@args:
let
  s1 = import ./_fixtures/mounted.nix args;
  tryTo =
    v:
    let
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "REFUSED";
  id = builtins.toJSON {
    declared = {
      reads = [ "thimble" ];
      site = builtins.toJSON [
        "s1:0"
        [
          "aspects"
          "main"
          "includes"
          0
        ]
      ];
    };
  };
  pair = s1.framework {
    modules = [
      { aspects.main = s1.shared; }
      {
        aspects.main.lambdas.${id} = {
          inherit id;
          fn = { thimble, ... }: { description = "other-${thimble}"; };
          codomain = "guard";
        };
      }
      {
        aspects.main = { config, ... }: {
          includes = [ ({ bobbin, ... }: { description = "B-${bobbin}"; }) ];
        };
      }
    ];
  };
in
{
  flake.tests.table-pair-as-data = {
    test-a-pair-in-one-table-is-refused-as-data = {
      expr =
        let
          answer = pair.door {
            inherit id;
            context = s1.ctx;
            sources = s1.srcs;
          };
        in
        {
          code = answer.left.code or "served";
          tables = answer.left.witness.tables or null;
          # another closure of the same aspect is served
          others = tryTo (
            map (n: (pair.fire s1.ctx n).description) (
              builtins.filter (n: n.body.id != id) (s1.guardsIn pair.r.config.aspects.main)
            )
          );
          enumerated = tryTo (s1.registered pair.r.config.lambdas);
        };
      expected = {
        code = "duplicate-registration";
        tables = 2;
        others = [ "B-b" ];
        enumerated = "REFUSED";
      };
    };
  };
}
