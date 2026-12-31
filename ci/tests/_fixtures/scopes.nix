# Aspects written through the loader and listed by three thimbles, read through gen-aspects' relation. With one
# scope alone, a value taken from the wrong scope cannot be seen.
{
  genRules,
  genAspects,
  genMerge,
  genPrelude,
  ...
}@args:
let
  m = import ./mounted.nix args;
  t = genMerge.types;
  mark = n: { nixos.marks = [ n ]; };
  inner = { thimble, ... }: mark "in-${thimble}";
  thimbles = [
    "d"
    "e"
    "f"
  ];
  # `aspects` listed by the three thimbles, each at the names `lists` gives it, with the bobbins
  # `bobbins.<thimble>` below it: how many instances the three have together, and what each is served.
  treeOf = lists: treeWith { inherit lists; };
  treeWith =
    {
      lists ? (_: [ "a" ]),
      bobbins ? { },
    }:
    aspects:
    let
      e = m.framework {
        closed = true;
        modules = [ { inherit aspects; } ];
      };
      cnf = {
        nodeKinds = m.D;
        keySemantics.nixos.category = "class";
        aspectModules = [ (genRules.lambdasMount "lambdas") ];
        ref = e.door;
      };
      tree = e.r.config.aspects;
      inherit (genAspects.graphFacts cnf tree) nodeIdOf;
      r =
        genAspects.instancesFor cnf tree
          {
            suppliers = builtins.listToAttrs (
              map (n: {
                name = m.src n;
                value.thimble = n;
              }) thimbles
              ++ map (n: {
                name = m.src n;
                value.bobbin = n;
              }) (builtins.concatLists (builtins.attrValues bobbins))
            );
            containment = builtins.listToAttrs (
              map (name: {
                inherit name;
                value = entity null "thimble" name;
              }) thimbles
              ++ builtins.concatMap (
                parent:
                map (name: {
                  inherit name;
                  value = entity parent "bobbin" name;
                }) bobbins.${parent}
              ) (builtins.attrNames bobbins)
            );
            cuts = { };
          }
          (
            genPrelude.genAttrs thimbles (n: {
              members = map (a: nodeIdOf.${a}) (lists n);
              sources.thimble = m.src n;
            })
          );
      entity = parent: key: n: {
        inherit parent key;
        identity = m.src n;
        marked = false;
        bindings = { };
      };
      listed = x: builtins.concatLists (builtins.attrValues x);
      # What a function gives in place, inside its own instance, stands in that instance's list.
      contentOf =
        entry:
        (if (entry.nixos or null) == null then [ ] else [ entry.nixos ])
        ++ builtins.concatMap contentOf (
          builtins.filter (x: builtins.isAttrs x && !(m.isGuard x)) (entry.includes or [ ])
        );
      contentAt =
        n:
        builtins.concatMap (x: contentOf r.vertices.${x.key}.entry) (
          builtins.genericClosure {
            startSet = map (key: { inherit key; }) (listed r.reaches.${n});
            operator = x: map (key: { inherit key; }) (listed (r.nestedAt.${n}.${x.key} or { }));
          }
        );
      marksOf =
        modules:
        (genMerge.evalModuleTree { } (
          [
            {
              options.marks = genMerge.mkOption {
                type = t.listOf t.str;
                default = [ ];
              };
            }
          ]
          ++ modules
        )).config.marks;
    in
    {
      # the field `sub` of the entry each thimble reaches at `a`, or `null` where the read is refused
      field = genPrelude.genAttrs thimbles (
        n:
        let
          read = builtins.tryEval r.vertices.${builtins.head (listed r.reaches.${n})}.entry.sub.description;
        in
        if read.success then read.value else null
      );
      instances = builtins.length (builtins.attrNames r.instantiates);
      served = genPrelude.genAttrs thimbles (n: marksOf (contentAt n));
    };
in
{
  inherit
    mark
    inner
    thimbles
    treeOf
    treeWith
    ;
}
