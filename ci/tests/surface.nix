# THE PUBLISHED SURFACE. Nothing else is exported: the pattern reader, the shared walk and the site
# encoder are internal. `finiteHeads` is deliberately absent: the over-approximation refusal belongs
# to the first analysis that reads a door rule's heads, and none exists.
{ genRules, ... }:
{
  flake.tests.surface = {
    test-the-published-surface = {
      expr = builtins.attrNames genRules;
      expected = [
        "abnormality"
        "conditionalEdge"
        "defunctionalize"
        "kindRelation"
        "lambdas"
        "lambdasMount"
        "mkApply"
        "refRelation"
        "registrations"
        "revRelation"
        "terminalSlots"
        "typedRelationalProgram"
      ];
    };
    # P3 row 20: `mkApply`'s field is `nodeKinds`. Its formals are native and closed, so the old
    # name passed today aborts uncatchably; its absence is read from the formals.
    test-mkapply-field-is-nodekinds-and-the-old-name-is-absent = {
      expr = {
        old = builtins.functionArgs genRules.mkApply ? entityKinds;
        new = builtins.functionArgs genRules.mkApply ? nodeKinds;
      };
      expected = {
        old = false;
        new = true;
      };
    };
  };
}
