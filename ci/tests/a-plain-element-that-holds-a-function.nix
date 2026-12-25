# WHAT A MODULE DEFINES FOR A PLAIN ELEMENT THAT HOLDS A FUNCTION OF A BOBBIN, read at a thimble with two bobbins. The function has no one value there, so a
# module that reads it can't be answered. The thimble was served without the element's content before the modules were asked for
# elements at all, and it is served so still. Where a function of a bobbin stands in the list as well, it was never served:
# there the module is asked, and its reading refuses by name. At the bobbin's own node the function has a value, and all is there.
{
  genAspects,
  genMerge,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  inherit (genMerge) mkIf mkOption;
  inherit (m) src;
  list = mkOption {
    type = genMerge.types.listOf genMerge.types.str;
    default = [ ];
  };
  entity = parent: key: n: {
    inherit parent key;
    identity = src n;
    marked = false;
    bindings = { };
  };
  # what the first element of `main`'s list holds at `told`, at the thimble `h`, which has the bobbins `v` and `w`, and at `v`
  toldBy =
    includes: reads:
    let
      f = m.framework {
        cnf = {
          nodeKinds = [
            "thimble"
            "bobbin"
          ];
          keySemantics = {
            chan = {
              category = "channel";
              option = list;
            };
            told = {
              category = "channel";
              option = list;
            };
          };
        };
        closed = true;
        extra = [
          (
            { config, name, ... }:
            {
              told = mkIf (builtins.match "\\[.*" name != null) (if reads then [ "t" ] ++ config.sub.chan or [ ] else [ "t" ]);
            }
          )
        ];
        modules = [
          { aspects.w.sub = { bobbin, ... }: { chan = [ bobbin ]; }; }
          ({ config, ... }: { aspects.main = { thimble, ... }: { includes = includes config.aspects; }; })
        ];
      };
      aspects = f.r.config.aspects;
      main = (genAspects.graphFacts f.cnf aspects).nodeIdOf.main;
      r =
        genAspects.instancesFor f.cnf aspects
          {
            suppliers.${src "h"}.thimble = "h";
            suppliers.${src "v"}.bobbin = "v";
            suppliers.${src "w"}.bobbin = "w";
            containment.h = entity null "thimble" "h";
            containment.v = entity "h" "bobbin" "v";
            containment.w = entity "h" "bobbin" "w";
          }
          {
            h = {
              members = [ main ];
              sources.thimble = src "h";
            };
            v = inner "v";
            w = inner "w";
          };
      inner = n: {
        members = [ main ];
        sources = {
          thimble = src "h";
          bobbin = src n;
        };
      };
      at =
        n:
        let
          x = builtins.head r.vertices.${builtins.head r.reaches.${n}.main}.entry.includes;
          v = builtins.tryEval (builtins.deepSeq (x.told or null) (x.told or null));
        in
        if v.success then v.value else "refused";
    in
    {
      outer = at "h";
      inner = at "v";
    };
  held.sub = { bobbin, ... }: { chan = [ bobbin ]; };
  function = { bobbin, ... }: { chan = [ "f" ]; };
in
{
  flake.tests.a-plain-element-that-holds-a-function.test-its-thimble-is-served-as-before = {
    expr = {
      plain = toldBy (_: [ { chan = [ "p" ]; } ]) true;
      holds = toldBy (_: [ held ]) true;
      # told by what the element holds, not by what the module reads of it
      holdsUnread = toldBy (_: [ held ]) false;
      # a finished aspect that a function of the thimble gives
      given = toldBy (a: [ ({ thimble, ... }: a.w) ]) true;
      besideAFunction = toldBy (_: [
        held
        function
      ]) true;
      besideAFunctionUnread = toldBy (_: [
        held
        function
      ]) false;
    };
    expected =
      let
        t = [ "t" ];
        v = [
          "t"
          "v"
        ];
      in
      {
        plain = {
          outer = t;
          inner = t;
        };
        holds = {
          outer = null;
          inner = v;
        };
        holdsUnread = {
          outer = null;
          inner = t;
        };
        given = {
          outer = [ ];
          inner = v;
        };
        besideAFunction = {
          outer = "refused";
          inner = v;
        };
        besideAFunctionUnread = {
          outer = t;
          inner = t;
        };
      };
  };
}
