# LOCK, until den-hoag-m4ows is cured. An outer function's instance is shared by every value of a coordinate it does not take,
# and an inner function that takes one fires in it once, for the first value. So an aspect module that looks into such an
# element would be told another reader's value. It is REFUSED by name, through `config` and through `options`.
#
# `innerTakesBobbin`: two users of a host read it, the inner function takes the user. `innerTakesThimble`: two hosts of a
# cluster, the inner one takes the host. A cell that turns red here has let a module look at an element: a silent leak between users or hosts,
# unless m4ows is cured first. RED: the elements, or the `options`, of the evaluation without guards handed to the module.
{ genAspects, genMerge, ... }@args:
let
  m = import ./_fixtures/mounted.nix args;
  channel = {
    category = "channel";
    option = genMerge.mkOption {
      type = genMerge.types.listOf genMerge.types.str;
      default = [ ];
    };
  };
  # what `main` holds at `out` for a reader, where `module` writes it
  read =
    module: definition: context:
    let
      f = m.framework {
        cnf.keySemantics = {
          nixos.category = "class";
          chan = channel;
          out = channel;
        };
        extra = [ module ];
        modules = [ { aspects.main = definition; } ];
      };
      v = (f.fire context f.r.config.aspects.main).out;
      r = builtins.tryEval (builtins.deepSeq v v);
    in
    if r.success then r.value else "refused";
  write = name: v: { out = genMerge.mkIf (name == "main") [ v ]; };
  looks =
    first: elements:
    if builtins.any (x: builtins.isAttrs x && (x.chan or [ ]) == [ first ]) elements then
      "sees ${first}"
    else
      "sees nothing";
  ways = first: {
    config = { name, config, ... }: write name (looks first config.includes);
    options = { name, options, ... }: write name (looks first options.includes.value);
  };
  count = { name, config, ... }: write name (toString (builtins.length config.includes));
  # the outer function takes one coordinate, the inner one the other; both readers share the outer one
  innerTakesBobbin = {
    definition =
      { thimble, ... }:
      {
        description = "o";
        includes = [ ({ bobbin, ... }: { chan = [ bobbin ]; }) ];
      };
    first = {
      thimble = "h1";
      bobbin = "ann";
    };
    second = {
      thimble = "h1";
      bobbin = "bob";
    };
  };
  innerTakesThimble = {
    definition =
      { bobbin, ... }:
      {
        description = "o";
        includes = [ ({ thimble, ... }: { chan = [ thimble ]; }) ];
      };
    first = {
      bobbin = "c1";
      thimble = "h1";
    };
    second = {
      bobbin = "c1";
      thimble = "h2";
    };
  };
  readers = module: p: {
    first = read module p.definition p.first;
    second = read module p.definition p.second;
  };
  refused = {
    first = "refused";
    second = "refused";
  };
in
{
  flake.tests.shared-element = {
    test-an-element-of-another-user-is-not-read = {
      expr = builtins.mapAttrs (_: module: readers module innerTakesBobbin) (ways "ann");
      expected = {
        config = refused;
        options = refused;
      };
    };
    test-an-element-of-another-host-is-not-read = {
      expr = builtins.mapAttrs (_: module: readers module innerTakesThimble) (ways "h1");
      expected = {
        config = refused;
        options = refused;
      };
    };
    # CONTROL: a module that does not look into an element is served
    test-control-the-elements-are-counted = {
      expr = readers count innerTakesBobbin;
      expected = {
        first = [ "1" ];
        second = [ "1" ];
      };
    };
  };
}
