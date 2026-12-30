{
  genRules,
  genAlgebra,
  genIdentity,
  genAspects,
  genProgram,
  genMerge,
  ...
}@args:
let
  w = import ./_fixtures/world.nix args;
  f = w.framework {
    modules = [
      {
        fw.aspects.top = { thimble, ... }: {
          child = ctx: { description = ctx.bobbin or "none"; };
          named = { bobbin, ... }: { description = bobbin; };
        };
      }
    ];
  };
  run =
    opts:
    let
      door = genRules.mkApply (
        {
          inherit (f) cnf;
          lambdas = f.config.lambdas;
        }
        // opts
      );
      call =
        id:
        door {
          inherit id;
          context = w.ctx;
          sources = w.srcs;
        };
      outer = (call (f.node "top").body.id).right;
      open = outer.output.child;
    in
    {
      inherit open;
      named = outer.output.named;
      result = (call open.body.id).right.output;
    };
  narrow = run {
    declared = [
      "thimble"
      "bobbin"
    ];
    nodeKinds = [
      "thimble"
      "spool"
    ];
  };
  full = run { };
in
{
  flake.tests.nested-pattern-domain = {
    # As documented by gen-aspects, an id determines content within one relation only.
    test-open = {
      expr = [
        (narrow.open.__openDomain or null)
        (full.open ? __openDomain)
        (narrow.named ? __openDomain)
        (narrow.open.body.id == full.open.body.id)
        narrow.result
        full.result
      ];
      expected = [
        [ "thimble" ]
        false
        false
        true
        { description = "none"; }
        { description = "b"; }
      ];
    };
    test-either-restriction = {
      expr = map (o: (run o).open.__openDomain or null) [
        { declared = [ "bobbin" ]; }
        { nodeKinds = [ "spool" ]; }
        { nodeKinds = [ ]; }
      ];
      expected = [
        [ "bobbin" ]
        [ "spool" ]
        [ ]
      ];
    };
  };
}
