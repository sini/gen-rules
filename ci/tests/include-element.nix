# A DECLARED INCLUDE ELEMENT (gen-aspects `mkIncludeElement`) is the framework's own record: both walks,
# the loader's and the door's, carry it as written. Its payload is not an aspect position, so a function in
# it is no closure of the lowering, and a payload nobody reads is never forced (ADR-0027).
#
# RED (measured at gen-rules 748f04cf): `listAt` took every element for an aspect. The loader turned a
# payload's function into a door node, the door refused the same record with `guard-codomain`, and a
# throwing payload threw when only the element's tag was read.
{
  genAspects,
  genMerge,
  ...
}@args:
let
  w = import ./_fixtures/world.nix args;
  inherit (w) framework ctx srcs;
  el = genAspects.mkIncludeElement { elementSemantics.activate = { }; } "activate";
  run = { spool, ... }: { description = "ran-${spool}"; };
  policy = el { fn = run; };
  isFn = builtins.isFunction;
  first = v: builtins.head v.includes;
  fxOf = value: framework { modules = [ { fw.aspects.a = value; } ]; };
  static = value: (fxOf value).node "a";
  table = value: builtins.length (w.registered (fxOf value).config.lambdas);
  # the same list as the body a function returns, read off the firing
  fired =
    includes:
    let
      f = fxOf ({ thimble, ... }: { inherit includes; });
    in
    f.fire ctx srcs (f.node "a");
  succeeds = v: (builtins.tryEval (builtins.deepSeq v v)).success;
in
{
  flake.tests.include-element = {
    # the payload's function is the framework's to call: still a function, and registered nowhere
    test-a-static-payload-is-carried-as-written = {
      expr = {
        kept =
          isFn
            (first (static {
              includes = [ policy ];
            })).payload.fn;
        registered = table { includes = [ policy ]; };
      };
      expected = {
        kept = true;
        registered = 0;
      };
    };

    test-a-fired-payload-is-carried-as-written = {
      expr = succeeds (first (fired [ policy ])).tag && isFn (first (fired [ policy ])).payload.fn;
      expected = true;
    };

    # reading the element's tag never reads its payload
    test-an-unread-payload-is-never-forced = {
      expr = map (v: (first v).tag) [
        (static { includes = [ (el (throw "payload")) ]; })
        (fired [ (el (throw "payload")) ])
      ];
      expected = [
        "activate"
        "activate"
      ];
    };

    # a property wrapper round an element is kept, and what it wraps is still an element
    test-a-wrapped-payload-is-carried-as-written = {
      expr =
        let
          v = first (static {
            includes = [ (genMerge.mkIf true policy) ];
          });
        in
        [
          v._type
          (isFn v.content.payload.fn)
        ];
      expected = [
        "if"
        true
      ];
    };

    # the controls: the same function as an ordinary element, below a marker that is not the literal
    # `true`, and in a record at an aspect position that is no list element, is lowered as ever
    test-only-the-marked-list-element-is-carried = {
      expr = {
        plain = isFn (
          first (static {
            includes = [ run ];
          })
        );
        unmarked =
          isFn
            (first (static {
              includes = [ (policy // { __includeElement = false; }) ];
            })).payload.fn;
        elsewhere = isFn (static { child = policy; }).child.payload.fn;
        registered = table {
          includes = [
            run
            policy
          ];
        };
      };
      expected = {
        plain = false;
        unmarked = false;
        elsewhere = false;
        registered = 1;
      };
    };
  };
}
