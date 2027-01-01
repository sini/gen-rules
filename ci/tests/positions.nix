{ genMerge, ... }@args:
let
  w = import ./_fixtures/world.nix args;
  inherit (builtins) head unsafeGetAttrPos;
  thread = mark: {
    name = "thread";
    description = "a thread";
    nixos = {
      _file = "thread-module";
      options.mark = genMerge.mkOption {
        type = genMerge.types.str;
        description = "Mark on this thread";
      };
      config.mark = mark;
    };
  };
  left = thread "left";
  right = thread "right";
  first = v: head v.includes;
  hold = x: { includes = [ x ]; };
  f = w.framework {
    modules = [
      {
        fw.aspects = {
          a = hold left;
          b = hold right;
          c = { thimble, ... }: hold (thread thimble);
          nested.child = left;
          cond = hold (genMerge.mkIf true left);
          force = hold (genMerge.mkForce left);
          bad = { thimble, ... }: { description = _: thimble; };
        };
      }
    ];
  };
  a = first (f.node "a");
  b = first (f.node "b");
  fired = first (w.fire1 f "c");
  kept = x: k: unsafeGetAttrPos k left != null && unsafeGetAttrPos k x == unsafeGetAttrPos k left;
  read = x: (genMerge.evalModuleTree { } [ x.nixos ]).config.mark;
  decl =
    x:
    let
      o = (genMerge.evalModuleTree { } [ x.nixos ]).options.mark;
    in
    {
      inherit (o) description declarations loc;
    };
in
{
  flake.tests.positions = {
    test-two-sightings-keep-the-written-name = {
      expr = builtins.all (x: kept x "name" && kept x "description") [
        a
        b
        (f.node "nested").child
        (first (f.node "cond")).content
        (first (f.node "force")).content
      ];
      expected = true;
    };
    test-a-result-keeps-its-position = {
      expr = kept fired "name" && kept fired "description";
      expected = true;
    };
    test-one-position-can-have-different-contents = {
      expr = map read [
        a
        b
        fired
      ];
      expected = [
        "left"
        "right"
        w.ctx.thimble
      ];
    };
    test-the-module-keeps-its-documentation-and-declaration = {
      expr =
        decl a == decl left
        && decl fired == decl left
        && (decl a).description == "Mark on this thread"
        && unsafeGetAttrPos "mark" a.nixos.options == unsafeGetAttrPos "mark" left.nixos.options;
      expected = true;
    };
    test-the-name-does-not-read-its-neighbours = {
      expr =
        (first (
          (w.framework {
            modules = [
              {
                fw.aspects.cold = hold {
                  name = "cold";
                  description = throw "unread description";
                  nixos = throw "unread module";
                };
              }
            ];
          }).node
            "cold"
        )).name;
      expected = "cold";
    };
    test-the-door-still-checks-data = {
      expr = w.throws (w.fire1 f "bad");
      expected = true;
    };
  };
}
