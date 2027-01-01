args:
{
  entry,
  reverse ? false,
  wrap ? false,
  weak ? false,
  poison ? false,
}:
let
  inherit (import ./world.nix args)
    R
    merge
    aspects
    moduleArgs
    ;
  declared = [
    "thimble"
    "bobbin"
  ];
  cnf = {
    inherit moduleArgs;
    nodeKinds = declared;
    keySemantics.nixos.category = "class";
    aspectModules = [ (R.lambdasMount "lambdas") ];
  };
  schema = aspects.mkAspectSchema cnf;
  raw = {
    path = [ "raw" ];
    retainsLifts = false;
  };
  load = R.defunctionalize {
    inherit cnf declared;
    key = "mixed";
    lambdasPath = [ "lambdas" ];
    aspectPaths =
      if reverse then
        [
          raw
          entry
        ]
      else
        [
          entry
          raw
        ];
  };
  own = { bobbin, ... }: throw "closure applied by the loader";
  body = {
    ranked = {
      nixos = own;
      includes = (if weak then merge.mkDefault else merge.mkForce) [ { description = "authored"; } ];
    };
    plain = {
      nixos = own;
      includes = [ { description = "plain"; } ];
    };
  };
  input = {
    aspects = body;
    raw = body // (if poison then { unrelated = throw "unrelated raw aspect forced"; } else { });
  };
  r = merge.evalModuleTree { } [
    { options.schema = schema.schemaOption; }
    (schema.mkAspectModule { })
    {
      options.lambdas = R.lambdas;
      options.raw = merge.mkOption { type = merge.lazyAttrsOf merge.raw; };
    }
    (load (if wrap then ({ ... }: input) else input))
  ];
  ranked = r.config.raw.ranked.includes;
in
{
  typed = builtins.length r.config.aspects.ranked.includes;
  rawKind = ranked._type;
  rawTagged = ranked ? __lift || ranked ? __authored;
  rawPlain = builtins.length r.config.raw.plain.includes;
}
