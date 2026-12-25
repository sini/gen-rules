# AN ASPECT THAT HOLDS A FUNCTION BESIDE PLAIN CONTENT, given by value in the list of a function, through this library's loader: what a module writes
# into it as an element, and what it says for somebody below its reader.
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
  # `main` at the thimble `t`, below it the bobbin `v`: the marks of all its instances
  given =
    f: how:
    let
      e = m.framework {
        cnf = {
          keySemantics.nixos.category = "class";
          nodeKinds = [
            "thimble"
            "bobbin"
          ];
        };
        extra = [
          (
            { name, config, ... }:
            {
              options.tag = genMerge.mkOption {
                type = t.str;
                default = "";
              };
              config.nixos = genMerge.mkIf (builtins.substring 0 1 name == "[" && config.tag != "") {
                marks = [ "m-${config.tag}" ];
              };
            }
          )
        ];
        modules = map (d: { aspects.f = d; }) f ++ [
          (
            { config, ... }:
            {
              aspects.main = { thimble, ... }: { includes = [ (how config.aspects.f) ]; };
            }
          )
        ];
      };
      aspects = e.r.config.aspects;
      entity = parent: key: n: {
        inherit parent key;
        identity = src n;
        marked = false;
        bindings = { };
      };
      r =
        genAspects.instancesFor e.cnf aspects
          {
            suppliers.${src "t"}.thimble = "t";
            suppliers.${src "v"}.bobbin = "v";
            containment.t = entity null "thimble" "t";
            containment.v = entity "t" "bobbin" "v";
          }
          {
            t = {
              members = [ (genAspects.graphFacts e.cnf aspects).nodeIdOf.main ];
              sources.thimble = src "t";
            };
          };
    in
    builtins.sort builtins.lessThan (
      marksOf (
        builtins.concatMap (x: if x.entry.nixos or null == null then [ ] else [ x.entry.nixos ]) (
          builtins.attrValues r.vertices
        )
      )
    );
  tagged = mark "p" // {
    tag = "f";
  };
  written = [
    "f"
    "m-f"
    "p"
  ];
in
{
  flake.tests.half-a-function-given-by-value = {
    # RED before: no `m-f`
    test-a-module-writes-into-the-element = {
      expr = {
        listed = given [ tagged ({ thimble, ... }: mark "f") ] (f: f);
        # a function alone
        whole = given [ ({ thimble, ... }: mark "f" // { tag = "f"; }) ] (f: f);
        wholeResult = given [ tagged ({ thimble, ... }: mark "f") ] (f: { thimble, ... }: f);
      };
      expected = {
        listed = written;
        whole = [
          "f"
          "m-f"
        ];
        wholeResult = written;
      };
    };
    # One of its definitions speaks for a bobbin below this thimble, and has an instance of its own there. RED before: `m-f p`, without a word of
    # the bobbin, or no instance at all. What a module writes into the aspect it writes into each.
    test-one-that-speaks-for-somebody-below-is-not-served-short = {
      expr = given [ tagged ({ bobbin, ... }: mark "b") ] (f: f);
      expected = [
        "b"
        "m-f"
        "m-f"
        "p"
      ];
    };
  };
}
