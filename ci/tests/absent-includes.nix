# A definition that writes no `includes` defines none. The loader writes the key at every aspect
# position holding a class key (so the key set never waits on a class value), and where the
# definition wrote no `includes` and lifts nothing, the value it writes there contributes no
# definition: it takes no part in the priority contest, as an option a nixpkgs definition leaves
# unset contributes nothing to it. An `includes` the definition does write, `[ ]` included, competes
# at its own priority.
#
# RED (measured at gen-rules 6dffb4fc, gen-aspects cdc8ba4a): the loader wrote `includes = [ ]` at
# the default priority for every definition with a class key, the door's output included, so
# `beside-content`, `override-beside-content`, the nested position's list and the fired carrier read
# `[ ]`: the other definition's unwritten list outranked the `mkDefault` one. The `{ }` beside it
# and the definition alone kept the list, because neither has a class key.
#
# `a-fired-body-alone-holds-a-list` holds on main and is red where the door writes the loader's
# empty `mkMerge`: a fired body that is its aspect's only one is read as it stands, unmerged.
{
  genMerge,
  ...
}@args:
let
  m = import ./_fixtures/mounted.nix args;
  merge = genMerge;
  el = d: { description = d; };
  def = k: v: {
    key = k;
    config.aspects.x = v;
  };
  listed = withDefault: k: v: [
    (def "a" ({ includes = withDefault [ (el "Y") ]; } // { nixos.marker = "a"; }))
    (def k v)
  ];
  defaulted = listed merge.mkDefault;
  read =
    modules:
    map (e: e.description or "?") (m.framework { inherit modules; }).r.config.aspects.x.includes;
  readSub =
    modules:
    map (e: e.description or "?") (m.framework { inherit modules; }).r.config.aspects.x.sub.includes;
  # the door's output: `x` fired for the fixture's context, a carrier through the content law
  fired =
    modules:
    let
      f = m.framework { inherit modules; };
    in
    f.fire m.ctx f.r.config.aspects.x;
  firedIncludes =
    modules:
    let
      i = (fired modules).includes or [ ];
    in
    if builtins.isList i then map (e: e.description or "?") i else "not a list: ${builtins.typeOf i}";
in
{
  flake.tests.absent-includes = {
    # the defect: a definition with content and no `includes` beside a default list
    test-default-list-beside-content-is-kept = {
      expr = {
        beside-content = read (defaulted "b" { nixos.marker = "b"; });
        override-beside-content = read (
          listed (merge.mkOverride 900) "b" {
            nixos.marker = "b";
          }
        );
      };
      expected = {
        beside-content = [ "Y" ];
        override-beside-content = [ "Y" ];
      };
    };

    # the nested position's own list, read at its own key
    test-nested-default-list-beside-content-is-kept = {
      expr = readSub [
        (def "a" {
          sub = {
            includes = merge.mkDefault [ (el "Y") ];
            nixos.marker = "a";
          };
        })
        (def "b" { sub.nixos.marker = "b"; })
      ];
      expected = [ "Y" ];
    };

    # the door's output: two closures meet in the content law, and the one that wrote no `includes`
    # does not outrank the default list
    test-fired-default-list-beside-fired-content-is-kept = {
      expr = firedIncludes [
        (def "a" (
          { thimble, ... }:
          {
            includes = merge.mkDefault [ (el "Y-${thimble}") ];
            nixos.marker = "a";
          }
        ))
        (def "b" ({ thimble, ... }: { nixos.marker = "b-${thimble}"; }))
      ];
      expected = [ "Y-x" ];
    };

    # one closure alone: its output is read as it stands, so where it wrote no `includes` it holds
    # a list, the declared default, never an undischarged definition
    test-a-fired-body-alone-holds-a-list = {
      expr = firedIncludes [ (def "b" ({ thimble, ... }: { nixos.marker = "b-${thimble}"; })) ];
      expected = [ ];
    };

    # the gate's shrink (den-hoag-7z9yc (d) review): an `includes` a closure does write, `[ ]` at the
    # default priority or under `mkForce`, is a definition, kept in the door's output and outranking a
    # `mkDefault` list written beside it
    test-an-authored-empty-list-is-kept-and-outranks-a-default = {
      expr = {
        alone = (fired [ (def "b" ({ thimble, ... }: { includes = [ ]; })) ]) ? includes;
        plain = firedIncludes [
          (def "a" (
            { thimble, ... }:
            {
              includes = merge.mkDefault [ (el "Y-${thimble}") ];
              nixos.marker = "a";
            }
          ))
          (def "b" ({ thimble, ... }: { includes = [ ]; }))
        ];
        forced = firedIncludes [
          (def "a" (
            { thimble, ... }:
            {
              includes = merge.mkDefault [ (el "Y-${thimble}") ];
              nixos.marker = "a";
            }
          ))
          (def "b" ({ thimble, ... }: { includes = merge.mkForce [ ]; }))
        ];
        beside-content = firedIncludes [
          (def "a" (
            { thimble, ... }:
            {
              includes = merge.mkDefault [ (el "Y-${thimble}") ];
              nixos.marker = "a";
            }
          ))
          (def "b" (
            { thimble, ... }:
            {
              includes = [ ];
              nixos.marker = "b";
            }
          ))
        ];
      };
      expected = {
        alone = true;
        plain = [ ];
        forced = [ ];
        beside-content = [ ];
      };
    };

    # controls that hold on main: no class key beside it, and the definition alone
    test-default-list-beside-nothing-or-alone = {
      expr = {
        beside-empty = read (defaulted "b" { });
        alone = read [
          (def "a" ({ includes = merge.mkDefault [ (el "Y") ]; } // { nixos.marker = "a"; }))
        ];
      };
      expected = {
        beside-empty = [ "Y" ];
        alone = [ "Y" ];
      };
    };

    # a list the other definition does write competes at its own priority, and wins where it is higher
    test-a-written-list-competes-at-its-priority = {
      expr = {
        plain-list-wins = read (
          defaulted "b" {
            includes = [ (el "Z") ];
            nixos.marker = "b";
          }
        );
        written-empty-wins = read (
          defaulted "b" {
            includes = [ ];
            nixos.marker = "b";
          }
        );
        force-wins = read (
          defaulted "b" {
            includes = merge.mkForce [ (el "Z") ];
            nixos.marker = "b";
          }
        );
        override-wins = read (
          listed merge.mkDefault "b" {
            includes = merge.mkOverride 50 [ (el "Z") ];
            nixos.marker = "b";
          }
        );
        force-beside-content = read (
          listed merge.mkForce "b" {
            nixos.marker = "b";
          }
        );
      };
      expected = {
        plain-list-wins = [ "Z" ];
        written-empty-wins = [ ];
        force-wins = [ "Z" ];
        override-wins = [ "Z" ];
        force-beside-content = [ "Y" ];
      };
    };
  };
}
