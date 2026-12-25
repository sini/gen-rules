# AN EDITED COPY OF AN ASPECT THAT HOLDS A FUNCTION BESIDE PLAIN CONTENT (`config.aspects.f // { .. }`), in the list of a function, through this library's
# loader: the aspect is fired, then written over, as nixpkgs writes over its merged value. gen-delivery's cells have no loader, and a guard written as a
# term can't hold such an aspect. RED where the edit is dropped: `f p`.
{
  genAspects,
  genMerge,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  t = genMerge.types;
  inherit (m) src;
  mark = n: { nixos.marks = [ n ]; };
  marksOf =
    ms:
    (genMerge.evalModuleTree { } (
      [
        {
          options.marks = genMerge.mkOption {
            type = t.listOf t.str;
            default = [ ];
          };
        }
      ]
      ++ ms
    )).config.marks;
  # what the copy gives where `main` lists it: the marks of every instance, and the names its list holds
  copied =
    f: written:
    let
      e = m.framework {
        cnf.keySemantics.nixos.category = "class";
        modules = map (d: { aspects.f = d; }) f ++ [
          (
            { config, ... }:
            {
              aspects.main = { thimble, ... }: { includes = [ (config.aspects.f // written) ]; };
            }
          )
        ];
      };
      aspects = e.r.config.aspects;
      r =
        genAspects.instancesFor e.cnf aspects
          {
            suppliers.${src "t"}.thimble = "x";
            containment = { };
          }
          {
            one = {
              members = [ (genAspects.graphFacts e.cnf aspects).nodeIdOf.main ];
              sources.thimble = src "t";
            };
          };
      entries = map (v: v.entry) (builtins.attrValues r.vertices);
    in
    {
      marks = builtins.sort builtins.lessThan (
        marksOf (
          builtins.concatMap (x: if x.nixos or null == null then [ ] else [ x.nixos ]) (
            # what stands in a list as an element of its own, too
            entries ++ builtins.filter (x: builtins.isAttrs x && !(x.__guard or false)) (builtins.concatMap (x: x.includes or [ ]) entries)
          )
        )
      );
      listed = builtins.filter builtins.isString (builtins.concatMap (x: x.includes or [ ]) entries);
    };
  half = [
    ({ thimble, ... }: mark "f" // { includes = [ "r" ]; })
    (mark "p")
  ];
  withClassFunction = [
    ({ thimble, ... }: mark "f")
    { nixos = { thimble, ... }: { marks = [ "c" ]; }; }
  ];
in
{
  flake.tests.an-edited-copy-of-half-a-function = {
    test-the-edit-stands-over-what-was-fired = {
      expr = {
        unedited = copied half { description = "d"; };
        class = copied half (mark "e");
        listed = copied half { includes = [ "s" ]; };
      };
      expected = {
        unedited = {
          marks = [
            "f"
            "p"
          ];
          listed = [ "r" ];
        };
        class = {
          marks = [ "e" ];
          listed = [ "r" ];
        };
        listed = {
          marks = [
            "f"
            "p"
          ];
          listed = [ "s" ];
        };
      };
    };
    # The class value decides about a class function. RED where the list does: `c e`, and `f` alone.
    test-a-class-function-goes-with-its-class-value = {
      expr = {
        classWrittenOver = (copied withClassFunction (mark "e")).marks;
        listWrittenAnew = (copied withClassFunction { includes = [ ]; }).marks;
        # the class function that a function gave
        givenAndListWrittenAnew =
          (copied [
            ({ thimble, ... }: { nixos = { thimble, ... }: { marks = [ "c" ]; }; })
            (mark "p")
          ] { includes = [ "s" ]; }).marks;
      };
      expected = {
        classWrittenOver = [ "e" ];
        listWrittenAnew = [
          "c"
          "f"
        ];
        givenAndListWrittenAnew = [
          "c"
          "p"
        ];
      };
    };
    # The same in a plain list, by the sites gen-delivery follows: without its slot the function leads nowhere, and with it the function is
    # led to although the new list lacks it. RED where the copy's list is taken as it stands.
    test-a-class-function-of-a-plain-aspect-goes-with-its-class-value =
      let
        sites =
          written:
          let
            e = m.framework {
              cnf.keySemantics.nixos.category = "class";
              modules = [
                { aspects.k.nixos = { thimble, ... }: { marks = [ "c" ]; }; }
                { aspects.s = mark "s"; }
                ({ config, ... }: { aspects.main.includes = [ (config.aspects.k // written) ]; })
              ];
            };
            facts = genAspects.graphFacts e.cnf e.r.config.aspects;
            leadsTo =
              s:
              if s.kind != "local" then
                s.kind
              else if facts.nodeData.${s.target}.__guard or false then
                "function"
              else
                s.target;
          in
          map (s: { ${s.kind} = map leadsTo (s.sites or [ ]); }) facts.includeSitesOf.main;
      in
      {
        expr = {
          unedited = sites { description = "d"; };
          classWrittenOver = sites (mark "e");
          listWrittenAnew = sites { includes = [ "s" ]; };
        };
        expected = {
          unedited = [ { local = [ ]; } ];
          classWrittenOver = [ { content = [ "content" ]; } ];
          listWrittenAnew = [
            {
              content = [
                "s"
                "function"
              ];
            }
          ];
        };
      };
  };
}
