{ genMerge, ... }@args:
let
  p = import ./_fixtures/returned-reference.nix args;
in
{
  flake.tests.returned-reference = {
    test-direct-and-returned-aspect-twins = {
      expr = {
        direct = (p.facts (_: [ (p.ref "y") ])).includesOf.main;
        returned = (p.fire (aspects: aspects.y)).description;
      };
      expected = {
        direct = [ "y" ];
        returned = "served";
      };
    };
    test-disabled-result-contributes-nothing = {
      expr = p.fire (_: genMerge.mkIf false (p.ref "y"));
      expected = { };
    };
    test-disabled-includes-leave-header-and-body-unread = {
      expr = p.unread;
      expected = [ ];
    };
  };
}
