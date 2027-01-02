# The one lowering's traversal (design Section 3 (b)), shared by its two sites: the framework's loader
# (defunctionalize.nix) and the door's own output (apply.nix). A lazy, structure-preserving map over an
# aspect-tree value. Positions come from gen-aspects' published classification surface (`keyCategory`),
# never a parallel membership list; a context closure is told from a module function by `mkIsModuleFn`.
#
# Each step returns `{ value; found; bad; }`, all three lazy and sharing one child walk: `value` is the
# lowered tree, `found` the closures met (position, id, closure), `bad` the functions no rule admits.
{
  T,
  aspects,
  merge,
  prelude,
}:
let
  tm = T.term;
  inherit (builtins)
    all
    attrNames
    concatLists
    elem
    elemAt
    filter
    functionArgs
    genList
    head
    isAttrs
    isFunction
    isList
    length
    listToAttrs
    mapAttrs
    removeAttrs
    ;
  genAttrs =
    ns: f:
    listToAttrs (
      map (n: {
        name = n;
        value = f n;
      }) ns
    );

  # The closure's pattern, read exactly as gen-aspects' context door reads it today
  # (`require-wrapped-closure.nix` `requireContextOf`, which retires to here: design Section 3, rework
  # note). `functionArgs` is `{ }` for `x:`, `{ ... }:` and `{ }:` alike, so the shape is read by
  # gen-prelude's `patternOf`, which holds gen's one `builtins.toXML` reading (owner-ruled;
  # option (c), not taken, is documented beside it in gen-prelude). This
  # record is walk's own policy over that reading: four kinds, `unreadable` for what no rule admits.
  patternOf =
    f:
    let
      # read as nixpkgs' `lib.functionArgs` reads it, and total as gen-aspects' `canTake` is: a functor whose
      # `__functor` does not yield a lambda, or whose `__functionArgs` is not a map to Booleans, is unreadable
      raw =
        if !(isAttrs f) then
          f
        else if isFunction f.__functor then
          f.__functor f
        else
          null;
      formals = if isAttrs f then f.__functionArgs or (functionArgs raw) else functionArgs f;
      readable =
        isFunction raw && isAttrs formals && all (b: b == true || b == false) (builtins.attrValues formals);
      # reached only when `readable`, and walk reads all of it but `formals`, so prelude's one
      # refusal left here is a rendering its parse does not read, which propagates by prelude's name
      shape = prelude.patternOf f;
      open = shape.kind == "named" || shape.ellipsis;
    in
    if !readable then
      {
        kind = "unreadable";
        formals = { };
        required = [ ];
        reads = [ ];
      }
    else if formals != { } then
      {
        kind = "formals";
        inherit formals;
        # a closed pattern accepts exactly its formals; an open one (ellipsis, or a functor over a bare
        # name) accepts any wider set. A primop under published formals is closed.
        closed = !open;
        required = filter (n: !formals.${n}) (attrNames formals);
        reads = attrNames formals;
      }
    # A header that binds its argument may read all of it. A functor can publish no arguments over a lambda
    # that takes some, so the lambda is asked.
    else if open && (shape.wholeArgumentBound || functionArgs raw != { }) then
      {
        kind = "open";
        formals = { };
        required = [ ];
        reads = null;
      }
    # `{ ... }:` binds nothing. A rule's identifier says so (`ruleReads`). An aspect's says `null`: from a
    # `[ ]` gen-aspects makes one instance for all, which no longer tells who asked for what it includes.
    else if open then
      {
        kind = "open";
        formals = { };
        required = [ ];
        reads = null;
        bindsNothing = true;
      }
    else if shape.kind == "set" then
      {
        kind = "empty";
        formals = { };
        required = [ ];
        reads = [ ];
      }
    else
      {
        kind = "unreadable";
        formals = { };
        required = [ ];
        reads = [ ];
      };

  # What the identifier of a closure at a rule position says it reads.
  ruleReads = p: if p.bindsNothing or false then [ ] else p.reads;

  # The door node's condition (design Section 3 (c)): `has` over the required formals, `always` else.
  conditionOf = p: if p.kind == "formals" then tm.all (map tm.has p.required) else tm.always;

  isCallable = v: isFunction v || (isAttrs v && v ? __functor);
  isPublishedCallable =
    v:
    v ? __functionArgs
    && all (k: k == "__functor" || k == "__functionArgs") (attrNames v)
    && isAttrs v.__functionArgs
    && all builtins.isBool (builtins.attrValues v.__functionArgs)
    && prelude.isApplicable v;

  # A rule is a function, its header written or published (`{ __functor; __functionArgs; }`, as nixpkgs'
  # `setFunctionArgs` makes it). A record with `ctor`, `over` or `body` is a clause of gen-program's first,
  # whether or not it can be called.
  isRule = v: isFunction v || v ? __functor && !(v ? ctor || v ? over || v ? body);
  # A published function in one step: the outermost header over the lambda that Nix applies in the end. Where the
  # header says no name and the lambda takes optional ones, it is handed none.
  publishedOf =
    v:
    let
      header = prelude.functionArgs v;
      lambda = (prelude.applicability v).head;
      taken = builtins.attrValues (if lambda == null then { } else functionArgs lambda);
    in
    {
      __functionArgs = header;
      __functor =
        _: if taken != [ ] && header == { } && all (o: o) taken then { ... }: lambda { } else lambda;
    };
  # Why a published function is no rule, or `null`. It is handed the names of its header and no others, so the
  # lambda has to be one that can be called by them. An optional name the header leaves out takes its default.
  faultOf =
    f:
    let
      said = f.__functionArgs;
      taken = functionArgs (f.__functor f);
      unsaid = filter (n: !taken.${n} && said.${n} or true) (attrNames taken);
      unknown = attrNames (removeAttrs said (attrNames taken));
      shape = prelude.patternOf (f.__functor f);
    in
    if (patternOf f).kind == "unreadable" then
      "a function whose published header cannot be read (`__functor` leads to no lambda, or `__functionArgs` is not a map to Booleans)"
    else if unsaid != [ ] then
      "a function whose published header leaves out, or calls optional, ${builtins.toJSON unsaid}, which its lambda requires"
    else if unknown != [ ] && shape.kind == "set" && !shape.ellipsis then
      "a function whose published header names ${builtins.toJSON unknown}, which its closed lambda does not accept"
    else
      null;
  # Where a rule path's table holds a published function: under its site, since the identifier says the header. So
  # a header is read for its own rule alone, and one that throws hides no rule beside it.
  ruleKey = site: builtins.toJSON { inherit site; };
  # A function no rule admits. At the loader the refusal is thrown at its position (forced only when that
  # position is read); in the door's output it is the codomain refusal's witness.
  refusedAt = mode: pos: f: why: {
    value =
      if mode.strict or false then
        f
      else
        throw "gen-rules.defunctionalize: ${mode.where or ""} at ${builtins.toJSON pos}: ${why}; write a closure with a formals pattern, an open pattern or `{ }:`";
    found = [ ];
    bad = [ { inherit pos why; } ];
  };
  # A derivation refers to itself (`out`, `all`), so a search for functions that enters one does not end.
  # Only a search asks this. A search has already forced every attribute it walks, so a value's reader reads
  # what it read before, but for one shape: a declared data key is not walked, so where `type` is such a key,
  # its value throws, and `outPath` and `drvPath` stand beside it, the host that uses the aspect reads it now.
  # `outPath` and `drvPath` are asked by name and never read, `type` last: a set holding all three says in
  # every way that it is a derivation, and is not searched even where it was written by hand.
  # `lib.toDerivation` gives no `drvPath`, so its result is searched as any set is.
  isDerivation = v: v ? outPath && v ? drvPath && (v.type or null) == "derivation";
  leaf = v: {
    value = v;
    found = [ ];
    bad = [ ];
  };
  combine = ws: {
    found = concatLists (map (w: w.found) ws);
    bad = concatLists (map (w: w.bad) ws);
  };

  # The module system's property wrappers, the four `_type`s gen-merge's `priority.nix` constructs
  # (`mkIf`; `mkMerge`; `mkOverride`, `mkForce`, `mkDefault`, `mkOptionDefault`; `mkOrder`, `mkBefore`,
  # `mkAfter`): their contents are lowered, never their conditions. A property belongs to the definition
  # it wraps and is discharged at the option that definition reaches (gen-merge `pushDownProperties`,
  # `dischargeProperties`), so a lowering that keeps the wrapper and lowers its content commutes with
  # that push-down. `k` is the step of the position the wrapper stands at: every step that can meet a
  # wrapper passes itself, so a wrapper is transparent wherever it stands. Any other `_type` is data,
  # as gen-merge's discharge reads it. The position steps into the wrapper as gen-merge's
  # `dischargePropertiesAt` addresses it (`"content"` for `if` and `override`; `"contents"` and the
  # index for `merge`), so a position is an address into the definition at both sites: the door's scope
  # positions are read as addresses into its output. An `order` wrapper steps `"content"` too, a step
  # `dischargePropertiesAt` does not take (it hands an order marker on as data, and `sortProperties`
  # unwraps it); `"content"` still names the field the door's address walks.
  wrapperAt =
    pos: v: k:
    if
      elem v._type [
        "if"
        "override"
        "order"
      ]
    then
      let
        w = k (pos ++ [ "content" ]) v.content;
      in
      # field by field, since the content is not opened before who reads the value has asked the condition
      {
        value = v // {
          content = w.value;
        };
        inherit (w) found bad;
        homes = w.homes or [ ];
      }
    else if v._type == "merge" then
      let
        ws = genList (
          i:
          k (
            pos
            ++ [
              "contents"
              i
            ]
          ) (elemAt v.contents i)
        ) (length v.contents);
      in
      combine ws
      // {
        value = v // {
          contents = map (w: w.value) ws;
        };
        homes = concatLists (map (w: w.homes or [ ]) ws);
      }
    else
      leaf v;

  # S1 arm (a): where the root holds an aspect collection, keyed by the collection's path. An
  # identifier is a JSON object, an address a JSON array, so the two never share a spelling.
  addressKey = p: builtins.unsafeDiscardStringContext (builtins.toJSON p);
  # the address of every proper prefix of a position, shortest first
  prefixKeys = pos: genList (i: addressKey (genList (j: elemAt pos j) (i + 1))) (length pos);
  # the sites (`siteOf`) a closure's table can stand under, from its module key's JSON text and its position's
  # `prefixKeys`: a rule path may be the configuration's own root, the empty position
  siteKeys = key: prefixes: map (a: "[${key},${a}]") ([ "[]" ] ++ prefixes);
  # a root key is an address, a JSON array: a site ends in its position, an array; a collection's
  # address ends in a name
  isAddress = k: builtins.substring 0 1 k == "[";
  isSite = k: isAddress k && builtins.substring (builtins.stringLength k - 2) 2 k == "]]";
  # whether an identifier names a closure written under a site: its own site, spelled inside it as a JSON
  # string, opens with that site's key and position. An unescaped `"site":` stands in an identifier once.
  filedUnder =
    site:
    let
      open = builtins.toJSON (builtins.substring 0 (builtins.stringLength site - 2) site);
      needle = "\"site\":" + builtins.substring 0 (builtins.stringLength open - 1) open;
      needles =
        if builtins.substring (builtins.stringLength site - 3) 3 site == "[]]" then
          [ needle ]
        else
          [
            (needle + ",")
            (needle + "]")
          ];
      blanks = map (_: "") needles;
    in
    id: builtins.replaceStrings needles blanks id != id;

  # The root's view of an aspect collection, keyed like it, every field lazy and built once per
  # evaluation, so lookups share it. An aspect's view holds its own table, the views of its nested
  # aspects, and for its `includes` the views of the aspect elements beside one index of their tables
  # (identifier to each record and the element holding it): reading that index forces the list and its
  # elements' own tables, the positions the merge forces to reach any door node in the list, and no
  # condition below them. A key is a nested aspect by its name (gen-aspects' `keyCategory`), told before
  # its value is read, so a class key's condition is never forced.
  viewOf =
    cnf: t: c:
    let
      # A guard carrier is a node through its coerced fragment: the typed positions of its module
      # functions and plain definitions, each `includes` element the home of its tables.
      # Its own table is empty, since its door nodes are load-time records the root
      # holds, and a plain definition's raw remainder holds no typed position, so it is never entered.
      # A guard leaf is told by gen-aspects' published accessor, never by reading its marker key (R12 rule V).
      isCarrier = v: aspects.isGuardLeaf v && v ? fragments;
      isNode = v: isCarrier v || (isAttrs v && !(aspects.isGuardLeaf v) && v ? ${t});
      # An option whose declared type holds no aspect holds no view, and is not opened to see.
      nested = k: k != t && k != "includes" && aspects.keyCategory cnf k == null && !(elem k plain);
      plain = aspects.plainOptions cnf;
      nodeView = v: nodeViewOf (if isCarrier v then carrierAspect v else v);
      # The coerced fragments' position trees, united: an aspect with an empty table
      # at every position, `includes` concatenated, a nested key's trees united one level down.
      # A nested position is a definition when its priority is not the default, `{ _type = "override"; content; }`,
      # or when none of its definitions survives discharge, the identity `mkIf false { }` (gen-merge
      # `partialAttrsOf`); its positions are its content's. A position's declared `includes` is
      # likewise a definition under its priority, or its declared default at `mkOptionDefault` (gen-merge
      # `partialSubmodule`), read through to its elements; the `mkIf false` identity reads as
      # none. Read bare, the abort is uncatchable (`expected a list but found a set`):
      # ci/tests/module-fn-beside-closure.nix's h1, h3, h5 and k1 cells. The view is a load-time one and
      # over-approximates: a typed element whose priority loses to the fired content is still registered,
      # while the served value is T4's. Whether a fired content beats a priority is a fire-time fact. For a
      # closure guard that is the merge-marker spec's F4(b), "Accepted WITH the ruling: the declared
      # opaque-pre-discharge limit"; for a record guard, the guard-carrier ruling, "A load-time choice must hold
      # for every fired content".
      carrierAspect = v: positionsAspect (map (f: f.body) (filter (f: f.coerced or false) v.fragments));
      positionsAspect =
        bs0:
        let
          bs = map (b: if b ? _type then b.content else b) bs0;
        in
        builtins.zipAttrsWith (_: positionsAspect) (map (b: removeAttrs b [ "includes" ]) bs)
        // {
          ${t} = { };
          includes = concatLists (
            map (
              b:
              let
                i = b.includes or [ ];
              in
              if isList i then
                i
              else if (i._type or null) == "override" then
                i.content
              else
                [ ]
            ) bs
          );
        };
      nodeViewOf = a: {
        # one step below the option (`lambdasMount`); where the schema lacks the mount, what stands at the name refuses itself
        own = a.${t}.${mountKey} or a.${t};
        keys = mapAttrs (k: v: if nested k && isNode v then nodeView v else null) a;
        includes =
          let
            els = filter isNode (if isList (a.includes or null) then a.includes else [ ]);
          in
          rec {
            views = map nodeView els;
            held = builtins.zipAttrsWith (_: hs: hs) (
              genList (
                i:
                mapAttrs (_: r: {
                  inherit r;
                  view = elemAt views i;
                }) (elemAt views i).own
              ) (length els)
            );
          };
      };
    in
    mapAttrs (_: a: if isNode a then nodeView a else null) c;

  # Every record registered under `id` in a view (`viewOf`), read along `pos`, the position the closure
  # was written at. Each step moves as the merged value does: an aspect name or a nested key to that
  # aspect, `includes` to every aspect element of the list (an element's index is its definition's,
  # never its merged position), and a step the merged value does not hold (a list index, a wrapper's
  # `merge`, a class key) stays. Each aspect reached is asked for `id` once; past an `includes` list
  # holding `id`, only the elements holding it are followed, and past one holding none, every element.
  # A module function's closures register in the table of the aspect the module system applied it in.
  # That is the aspect it was written at, unless gen-aspects coerced it, beside a second definition,
  # into an element of that aspect's `includes`: so where no table on `pos` holds `id`, the `includes`
  # elements of the aspects reached are asked, the deepest aspect first, and the first that holds `id`
  # answers. A lookup forces the aspects along `pos` and the `includes` lists on it, and an aspect's
  # `includes` off it only when the closure's own function sits there. `tableAtOf true` is the lookup
  # for a load-time id, whose record the root holds: it reads only the tables `pos` names, with no
  # coerced home, and past an `includes` list holding no record of `id` it follows no element.
  tableAt = tableAtOf false;
  tableAtOf =
    loadTime: view: pos: id:
    let
      own = vs: concatLists (map (v: if v.own ? ${id} then [ v.own.${id} ] else [ ]) vs);
      held = v: v.includes.held.${id} or [ ];
      none = {
        found = [ ];
        reached = [ ];
      };
      go =
        vs: steps:
        let
          s = head steps;
          moved = filter (v: v != null) (map (v: v.keys.${s} or null) vs);
        in
        if vs == [ ] || !(builtins.any builtins.isString steps) then
          none
        else if s == "includes" then
          let
            hs = concatLists (map held vs);
            next =
              if hs != [ ] then
                map (h: h.view) hs
              else if loadTime then
                [ ]
              else
                concatLists (map (v: v.includes.views) vs);
            r = go next (builtins.tail steps);
          in
          {
            found = map (h: h.r) hs ++ r.found;
            reached = next ++ r.reached;
          }
        else if builtins.isString s then
          let
            r = go (moved ++ filter (v: (v.keys.${s} or null) == null) vs) (builtins.tail steps);
          in
          {
            found = own moved ++ r.found;
            reached = moved ++ r.reached;
          }
        else
          go vs (builtins.tail steps);
      start = view.${head pos} or null;
      r = go [ start ] (builtins.tail pos);
      found = own [ start ] ++ r.found;
      reached = [ start ] ++ r.reached;
      coerced =
        i:
        if i < 0 then
          [ ]
        else
          let
            hs = held (elemAt reached i);
          in
          if hs != [ ] then map (h: h.r) hs else coerced (i - 1);
    in
    if pos == [ ] || start == null then
      [ ]
    else if found != [ ] || loadTime then
      found
    else
      coerced (length reached - 1);

  # Every identifier a root table registers (the `lambdas` the framework reads): the loader's records in
  # the root's site tables, and every record in every aspect table the root's collections reach, once each. An
  # instrument's read, never the door's: it forces every aspect, and so every condition on the way.
  # The records under one identifier unite by the door's rule (`==`), and differing ones are refused by
  # name: a record that names its own key passes the mount's check, so this is where it is caught.
  registrations =
    l:
    let
      ids =
        v:
        map (k: {
          name = k;
          value = v.own.${k};
        }) (attrNames v.own)
        ++ concatLists (map ids (v.includes.views ++ filter (x: x != null) (builtins.attrValues v.keys)));
      inTables = concatLists (
        map (k: concatLists (map ids (filter (x: x != null) (builtins.attrValues l.${k})))) (
          filter (k: isAddress k && !(isSite k)) (attrNames l)
        )
      );
      byId = builtins.zipAttrsWith (_: rs: rs) (
        map (k: l.${k}) (filter isSite (attrNames l))
        ++ map (k: { ${k} = l.${k}; }) (filter (k: !(isAddress k)) (attrNames l))
        ++ map (p: { ${p.name} = p.value; }) inTables
      );
      dup = filter (k: builtins.any (r: r != head byId.${k}) byId.${k}) (attrNames byId);
    in
    if dup != [ ] then
      throw "gen-rules.registrations: duplicate-registration: ${builtins.toJSON dup} are registered by records that differ"
    else
      # a published function is held under its site, and a refused one has no identifier
      builtins.sort builtins.lessThan (
        filter (id: id != null) (map (k: (head byId.${k}).id or k) (attrNames byId))
      );

  # S1 arm (a): the names under which `cnf.aspectModules` mounts gen-rules' registration table inside the
  # aspect submodule (`lambdasMount`). Read here, from the cnf both sites hand the walk, so the loader and
  # the door carry the same key by construction.
  mountKey = "gen-rules.lambdasMount";
  mountsOf =
    cnf:
    map (m: head (attrNames m.options)) (
      filter (m: isAttrs m && (m.key or null) == mountKey) (cnf.aspectModules or [ ])
    );

  # Outside the walk, which is made for every definition: it asks nothing of its mode.
  isProperty =
    v: isAttrs v && v ? _type && !(v ? __functor) && !(v ? __bodyTerm) && !(aspects.isGuardLeaf v);

  # Whether an override stands round a whole configuration, for a text that names it.
  overrides =
    v:
    isProperty v
    && (
      v._type == "override"
      || v._type == "if" && overrides v.content
      || v._type == "merge" && builtins.any overrides v.contents
    );
  heldByModules = [
    "imports"
    "require"
    "config"
    "options"
    "disabledModules"
  ];

  # mode = { cnf; declared; plain ? [ ]; idOf = pos: pattern: id; node = condition: refTerm: pattern: value; }
  walk =
    mode:
    let
      isModuleFn = aspects.mkIsModuleFn mode.cnf;
      category = aspects.keyCategory mode.cnf;
      moduleArgs = mode.cnf.moduleArgs;
      tableKeys = mountsOf mode.cnf;
      closureAt =
        pos: f:
        let
          p = patternOf f;
          id = mode.idOf pos p;
        in
        if p.kind == "unreadable" then
          refusedAt mode pos f
            "a function whose pattern cannot be read (a primop, or a functor whose __functor is not a lambda)"
        else
          {
            value = mode.node (conditionOf p) (tm.ref id) p;
            found = [
              {
                inherit pos id;
                fn = f;
                pattern = p;
              }
            ];
            bad = [ ];
          };

      aspectAt =
        pos: v:
        if isFunction v then
          # A module function at an aspect position is NOT entered (design Section 3 (b)): where the
          # framework mounts the table in the aspect submodule (S1 arm (a)), it is wrapped so that its
          # result passes the same lowering when gen-merge applies it. The door's `moduleFn` checks the
          # result instead, refusing a closure in it by name (apply.nix `mkApply`); without one it is
          # carried.
          if isModuleFn v then
            if mode ? moduleFn then
              {
                value = mode.moduleFn pos v;
                found = [ ];
                bad = [ ];
              }
            else
              leaf v
          else
            closureAt pos v
        else if mode ? ruleKey && v ? __functor then
          let
            f = publishedOf v;
            why = faultOf f;
            w =
              if why != null then
                refusedAt mode pos v why
              else if isModuleFn f then
                leaf v
              else
                closureAt pos f;
          in
          {
            inherit (w) value bad;
            # listing it reads no header; a refused one has no identifier
            found = [
              {
                key = mode.ruleKey pos;
                id = if w.found == [ ] then null else (head w.found).id;
                fn = f;
              }
            ];
          }
        else if isAttrs v && v ? __functor then
          # Pure published callable wrappers (`{ __functor; __functionArgs; }`, as `lib.setFunctionArgs`
          # builds) lower at load time like lambdas; den v1's `__functor` aspect form (with extra fields)
          # and door outputs (`mode.strict`) keep their existing treatment.
          if !(mode.strict or false) && isPublishedCallable v then
            if isModuleFn v then
              if mode ? moduleFn then
                {
                  value = mode.moduleFn pos v;
                  found = [ ];
                  bad = [ ];
                }
              else
                leaf v
            else
              closureAt pos v
          else if mode.strict or false then
            {
              value = v;
              found = [ ];
              bad = [
                {
                  inherit pos;
                  why = "a `__functor` record at an aspect position (design open item 9: the framework's vocabulary)";
                }
              ];
            }
          else
            leaf v
        else if aspects.isGuardLeaf v || (isAttrs v && v ? __bodyTerm) then
          leaf v
        else if isAttrs v && v ? _type then
          wrapperAt pos v aspectAt
        else if isAttrs v then
          attrsAt pos v
        else
          leaf v;

      # The whole configuration that a module function returned for one aspect, as `aspectAt` lowers it, but for an
      # override or an order round all of it, which the module system writes at each key.
      # The helpers are bound where they are asked for: a walk is made for every function, and a plain result asks none.
      configAt =
        at: pos: v:
        if !(isProperty v || at.unread or false) then
          aspectAt pos v
        else
          let
            # Settings beside the keys of a module, or brought by them. A function of the coordinates is refused there,
            # wherever it stands: one lifted from a class key would stand beside a definition that forces the class,
            # and what the body of any other says can't be judged before it fires. So is a key of a module that is
            # still among these settings: it stood under a condition, in an `mkMerge` or in `config`, where gen-merge
            # reads none, and what it names would be lost.
            broughtAt =
              pos: v:
              let
                w = aspectAt pos v;
                keys = namedIn v;
              in
              if !(isAttrs v) || v ? __functor || v ? __bodyTerm || aspects.isGuardLeaf v then
                w
              else
                w
                // {
                  value = merge.mkMerge [
                    w.value
                    (merge.mkIf (
                      keys != [ ] && refusedKey pos (head keys) || w.found != [ ] && refusedFunction (head w.found).pos
                    ) { includes = [ ]; })
                  ];
                };
            # the keys of a module that hold something, which as settings would be lost
            namedIn = v: filter (k: v ? ${k} && v.${k} != [ ] && v.${k} != { }) heldByModules;
            refusedKey =
              pos: k:
              throw "gen-rules.defunctionalize: ${mode.where or ""} at ${builtins.toJSON pos}: `${k}` is a key of a module and no setting, and stands under a condition, in an `mkMerge` or in `config`, in a result where `imports`, `require` or another key of a module stands beside settings; ${
                if k == "config" then
                  "write what it holds among the other settings"
                else
                  "write it in a module of its own, `{ ${k} = …; }`, beside the one that holds the settings, and a condition on a module inside that module"
              }";
            refusedFunction =
              pos:
              throw "gen-rules.defunctionalize: ${mode.where or ""} at ${builtins.toJSON pos}: a function of the coordinates, in a result where `imports`, `require` or another key of a module stands beside settings; write what it returns as a definition of its own, outside any module function: `{ host, ... }: { … }`";
            classesOf =
              v:
              filter (k: category k == "class") (
                attrNames (builtins.intersectAttrs v (mode.cnf.keySemantics or { }))
              );

            # As `aspectAt`, but for an order under it. Over the empty `includes` that `attrsAt` adds beside a class key an
            # override ranks a definition that is none, and the module system refuses it where it wins. It is left to do so:
            # a list of another definition may beat it, and which does is not known here (`overrides` names it in its text).
            overriddenAt =
              pos: v:
              if !(isProperty v) then
                aspectAt pos v
              else if v._type == "order" then
                orderedAt pos v
              else
                wrapperAt pos v overriddenAt;

            # What is refused under an override even where another definition is stronger, and not where a condition is off.
            refusedUnder =
              at: pos: v:
              if isProperty v then
                if v._type == "merge" then
                  builtins.any (x: x) (
                    genList (
                      i:
                      refusedUnder at (
                        pos
                        ++ [
                          "contents"
                          i
                        ]
                      ) (elemAt v.contents i)
                    ) (length v.contents)
                  )
                else if v._type == "if" then
                  v.condition && refusedUnder at (pos ++ [ "content" ]) v.content
                else
                  v._type == "override" && refusedUnder at (pos ++ [ "content" ]) v.content
              else if !(isAttrs v) || v ? __functor || v ? __bodyTerm || aspects.isGuardLeaf v then
                false
              else
                let
                  classes = classesOf v;
                  named = namedIn v;
                in
                if at.unread or false && (classes != [ ] || v ? includes || (aspectAt pos v).found != [ ]) then
                  throw "gen-rules.defunctionalize: ${mode.where or ""} at ${builtins.toJSON pos}: an override (`mkForce`, `mkDefault`, `mkOverride`) stands round a whole configuration (${quoted (attrNames v)}), in a result where `imports`, `require` or another key of a module stands beside settings; write the priority at each key: `{ <key> = mkForce …; }`"
                else if named != [ ] && all (k: (classAt (pos ++ [ k ]) v.${k}).lifts == [ ]) classes then
                  throw "gen-rules.defunctionalize: ${mode.where or ""} at ${builtins.toJSON pos}: an override (`mkForce`, `mkDefault`, `mkOverride`) stands round a set with `${head named}`, which is a key of a module and no setting; write ${
                    if head named == "config" then
                      "what it holds among the other settings, and the priority at each key"
                    else
                      "it among them without the override, and the priority at each key: `{ ${head named} = …; <key> = mkForce …; }`"
                  }"
                else
                  false;

            quoted = ks: builtins.concatStringsSep ", " (map (k: "`${k}`") ks);

            # An order round a whole configuration orders no list, and the module system would read its marker as settings.
            # It is refused at the keys that every reader of an aspect asks for, so a condition that is off leaves it
            # unread, and what stands under it is not looked at before.
            orderedAt =
              pos: v:
              let
                x = v.content;
                why =
                  if isAttrs x && !(x ? _type) && !(x ? __functor) && !(aspects.isGuardLeaf x) then
                    "a whole configuration (${quoted (attrNames x)}), and orders no list there; write it round the list it orders"
                  else
                    "a ${
                      if isAttrs x && aspects.isGuardLeaf x then
                        "guard"
                      else if isCallable x then
                        "function"
                      else if isAttrs x then
                        "whole configuration"
                      else
                        builtins.typeOf x
                    } in what a module function returned, and orders no list there; write it round the list it orders";
                refused = throw "gen-rules: ${mode.where or ""} at ${builtins.toJSON pos}: a `mkOrder`, `mkBefore` or `mkAfter` stands round ${why}";
                semantics = mode.cnf.keySemantics or { };
              in
              leaf (
                genAttrs (filter (k: category k == "class") (attrNames semantics) ++ [ "includes" ]) (_: refused)
              );
          in
          if !(isProperty v) then
            broughtAt pos v
          else if v._type == "order" then
            orderedAt pos v
          else if v._type == "override" then
            let
              w = overriddenAt pos v;
            in
            w
            // {
              value = merge.mkMerge [
                w.value
                # no definition, whatever it is ranked against: to read its condition is to refuse
                (merge.mkIf (refusedUnder at pos v) { includes = [ ]; })
              ];
            }
          else
            wrapperAt pos v (configAt at);

      isKeyRef =
        v:
        isAttrs v
        && !(v ? id_hash && v ? key && (v.__guard or false) != true)
        && (v.__keyRef or false) == true;

      keyRefResult = "a keyRef as the whole aspect result; put the keyRef in `{ includes = [ ref ]; }`";

      # The guard unpacks a whole-result mkIf only after its condition passes.
      checkConditionalResult =
        pos: v:
        if isAttrs v && (v._type or null) == "if" then
          v // { content = checkConditionalResult (pos ++ [ "content" ]) v.content; }
        else if isKeyRef v then
          throw "gen-rules.mkApply: guard-codomain: the closure's output holds ${keyRefResult} at ${builtins.toJSON pos}"
        else
          v;

      guardResultAt =
        pos: v:
        if isKeyRef v then
          (leaf v)
          // {
            bad = [
              {
                inherit pos;
                why = keyRefResult;
              }
            ];
          }
        else if isAttrs v && (v._type or null) == "if" then
          let
            w = aspectAt pos v;
          in
          w // { value = checkConditionalResult pos w.value; }
        else
          aspectAt pos v;

      # An aspect COLLECTION (the loader's aspect paths): each key names an aspect, so it is never
      # classified as a class key, `includes` or the mounted table; that happens at a node only. `homes`
      # holds each aspect's closures under its own position, so listing them reads names and no aspect.
      collectionAt =
        pos: v:
        if isAttrs v && v ? _type then
          wrapperAt pos v collectionAt
        else if isAttrs v then
          let
            ws = mapAttrs (n: aspectAt (pos ++ [ n ])) v;
          in
          {
            found = builtins.concatMap (w: w.found) (builtins.attrValues ws);
            bad = builtins.concatMap (w: w.bad) (builtins.attrValues ws);
            value = mapAttrs (_: w: w.value) ws;
            homes = map (n: {
              pos = pos ++ [ n ];
              inherit (ws.${n}) found;
            }) (attrNames ws);
          }
        else
          leaf v;

      # In the door's output (mode.strict) a function anywhere but a class key or an aspect position is
      # outside the guard codomain: gen-aspects would hold it as data.
      dataAt =
        pos: v:
        if isCallable v then
          {
            value = v;
            found = [ ];
            bad = [
              {
                inherit pos;
                why = "a function outside a class key or an aspect position";
              }
            ];
          }
        else if isAttrs v && !(isDerivation v) then
          let
            ws = mapAttrs (k: dataAt (pos ++ [ k ])) v;
          in
          combine (builtins.attrValues ws) // { inherit (leaf v) value; }
        else if isList v then
          combine (genList (i: dataAt (pos ++ [ i ]) (elemAt v i)) (length v)) // { inherit (leaf v) value; }
        else
          leaf v;

      includesAt =
        pos: v:
        if isAttrs v && v ? _type then
          wrapperAt pos v includesAt
        else if isList v then
          listAt pos v
        else if mode.strict or false then
          dataAt pos v
        else
          leaf v;

      listAt =
        pos: xs:
        let
          ws = genList (i: elementAt (pos ++ [ i ]) (elemAt xs i)) (length xs);
        in
        {
          found = builtins.concatMap (w: w.found) ws;
          bad = builtins.concatMap (w: w.bad) ws;
          value = map (w: w.value) ws;
        };

      # An include ELEMENT. A declared one (gen-aspects `mkIncludeElement`, marked by the literal
      # `true`) is the framework's own record: carried as written, its payload never read or lowered
      # (ADR-0027). A property wrapper round one is transparent, as at every position.
      elementAt =
        pos: v:
        # Re-entering a typed reference would lower its descendants again on every incoming path.
        if isAttrs v && v ? id_hash && v ? key && v ? meta.aspect-chain && !aspects.isGuardLeaf v then
          leaf v
        else if isAttrs v && (v.__includeElement or false) == true then
          leaf v
        else if isAttrs v && v ? _type && !(v ? __functor) then
          wrapperAt pos v elementAt
        else if isAttrs v && v ? __functor && v ? __functionArgs then
          let
            w = aspectAt pos v;
            args = v.__functionArgs;
          in
          w
          // {
            value =
              if isAttrs args && all builtins.isBool (builtins.attrValues args) then
                w.value
              else
                throw "gen-rules.defunctionalize: include element at ${builtins.toJSON pos} has invalid __functionArgs; supply a map from argument names to Booleans";
          }
        else
          aspectAt pos v;

      # At a class key the value is classified and not entered (design Section 3 (b), gate v2 G3). Every
      # field is lazy: the aspect's attribute set never depends on a class value, and a class value is
      # forced only when its own position, or the aspect's `includes` (where a lift lands), is read.
      #
      # A wrapper at a class key is lowered through like any other (`wrapperAt`), with one exception the
      # lift forces. A lift MOVES the class definition into a node in `includes`: `mkIf` is a condition
      # on that definition alone, so it moves with it, around the class value inside the lifted node's
      # output; the `includes` entry stays plain, so reading `includes` never forces the condition
      # (design Section 3 (b): "it adds no strictness"). `mkMerge` is structure: each content lifts as
      # its own node. An override or order property ranks a definition against its siblings at the
      # option it is discharged at, and the lift changes that option, so a liftable closure under one is
      # refused by name. `lifts` holds each lift with `wrap`, the wrappers its class value carries.
      classAt =
        pos: v:
        if
          isAttrs v
          && v ? _type
          && elem v._type [
            "if"
            "merge"
            "override"
            "order"
          ]
        then
          let
            # the wrapper's own structure, with each lowered content's lifts kept (`wrapperAt` keeps
            # `found` and `bad` only)
            ws =
              if v._type == "merge" then
                genList (
                  i:
                  classAt (
                    pos
                    ++ [
                      "contents"
                      i
                    ]
                  ) (elemAt v.contents i)
                ) (length v.contents)
              else
                [ (classAt (pos ++ [ "content" ]) v.content) ];
            lifts = concatLists (map (w: w.lifts) ws);
            ranked = v._type == "override" || v._type == "order";
            why = "a closure over coordinates at a class key under a property wrapper of `_type = \"${v._type}\"` (`mkOverride`/`mkForce`/`mkDefault`, or `mkOrder`/`mkBefore`/`mkAfter`): the lift moves the definition into `includes`, where that property would rank it against other definitions than the ones it was written beside";
          in
          if ranked && lifts != [ ] then
            {
              value =
                if mode.strict or false then
                  v
                else
                  throw "gen-rules.defunctionalize: ${mode.where or ""} at ${builtins.toJSON pos}: ${why}; ${
                    if v._type == "override" then
                      "write the definition itself as a function of the coordinates, outside any module function: `{ host, ... }: { nixos = mkDefault { … }; }`, with the priority on each key"
                    else
                      "write the closure at an aspect position (`includes`), with the property on the definition it ranks there"
                  }";
              lifts = [ ];
              found = [ ];
              bad = [ { inherit pos why; } ];
            }
          else
            combine ws
            // {
              value =
                if v._type == "merge" then
                  v // { contents = map (w: w.value) ws; }
                else
                  v // { content = (head ws).value; };
              lifts =
                if v._type == "if" then map (l: l // { wrap = x: v // { content = l.wrap x; }; }) lifts else lifts;
            }
        else if isCallable v then
          classLeafAt pos v
        else
          {
            value = v;
            lifts = [ ];
            found = [ ];
            bad = [ ];
          };

      classLeafAt =
        pos: v:
        let
          # Classified by the coordinates its pattern reads, before `isModuleFn` (G3/Q7 as amended,
          # den-hoag-6v77n): a nixpkgs-compatible module system looks every formal up in `_module.args`,
          # so a function reading a declared coordinate is a closure even when it also names a module
          # argument. A required formal outside `cnf.moduleArgs` is a coordinate; a defaulted one only
          # when a declared set names it, else it is the target's module argument with a default.
          p = patternOf v;
          required = filter (n: !(moduleArgs ? ${n})) p.required;
          coords =
            if p.kind == "formals" then
              required
              ++ filter (
                n: p.formals.${n} && !(moduleArgs ? ${n}) && mode.declared != null && elem n mode.declared
              ) (attrNames p.formals)
            else
              [ ];
          fnLike = coords != [ ] || !(isModuleFn v);
          liftable =
            fnLike
            && p.kind == "formals"
            && coords != [ ]
            && (mode.declared == null || all (n: elem n mode.declared) required);
          # no coordinate read: a class module, its arguments the class's module system's
          moduleFn = fnLike && (p.kind == "open" || (p.kind == "formals" && coords == [ ]));
          refused = fnLike && !liftable && !moduleFn;
          why = "a function at a class key that is neither a module function of `cnf.moduleArgs` nor a closure over declared coordinates";
        in
        {
          value =
            if liftable then
              { }
            else if refused && !(mode.strict or false) then
              throw "gen-rules.defunctionalize: ${mode.where or ""} at ${builtins.toJSON pos}: ${why}; declare a module function of `cnf.moduleArgs`, or a closure at an aspect position"
            else
              v;
          lifts =
            if liftable then
              [
                {
                  inherit pos coords;
                  fn = v;
                  pattern = p;
                  wrap = x: x;
                }
              ]
            else
              [ ];
          found = [ ];
          bad = if refused then [ { inherit pos why; } ] else [ ];
        };

      # `{ <class> = f; }`, f over coordinates C and module args M, becomes the aspect-position closure
      # `{ C }: { <class>.imports = [ <f with C applied, M kept> ]; }` (gate v2 G3): a door node in
      # `includes`. The class value is aspect content whatever formals remain, so a coordinate-only f
      # (M empty, not a module function of `cnf.moduleArgs` [gate v1 Q7]) lifts as any other does. A
      # class-key `mkIf` the closure was written under wraps the class value (`l.wrap`).
      liftOf =
        k: l:
        let
          margs = removeAttrs l.pattern.formals l.coords;
          # the coordinates the context holds: a defaulted one absent there takes its default
          coordsOf = ctx: builtins.intersectAttrs (genAttrs l.coords (_: null)) ctx;
          # a closed pattern is handed exactly its formals; an open one the
          # module system's arguments, as gen-merge hands any module function
          give = args: if l.pattern.closed then builtins.intersectAttrs l.pattern.formals args else args;
        in
        {
          __functionArgs = genAttrs l.coords (n: l.pattern.formals.${n});
          __functor = _: ctx: {
            ${k} = l.wrap {
              imports = [
                {
                  __functionArgs = margs;
                  __functor = _: m: l.fn (give (m // coordsOf ctx));
                }
              ];
            };
          };
        };

      # In the door's output (mode.strict) a closure's position is the address it stands at in the
      # lowered output, which the door's scope is keyed by (design Section 3 (f), G5) and gen-aspects
      # reads back there; at the loader it is the declaration's site, where the closure was written
      # (Section 3 (d)). The two differ only where a lift moves a definition: the lifted node stands in
      # `includes`, after the aspect's own elements, and a wrapped `includes` beside it stands inside
      # the merge the lift adds (`contents` 0, the lifted nodes `contents` 1).
      attrsAt =
        let
          addressed = mode.strict or false;
          carried = filter (k: k != "includes") aspects.structuralKeys ++ tableKeys;
          semantics = mode.cnf.keySemantics or { };
          plain = mode.plain or [ ];

        in
        pos: v:
        let
          lifted = builtins.concatMap (k: map (l: { inherit k l; }) ws.${k}.lifts) declaredKeys.right;
          landing =
            n:
            if isList (v.includes or [ ]) then
              pos
              ++ [
                "includes"
                (length (v.includes or [ ]) + n)
              ]
            else
              pos
              ++ [
                "includes"
                "contents"
                1
                n
              ];

          declaredKeys = builtins.partition (k: category k == "class") (
            attrNames (builtins.intersectAttrs v semantics)
          );
          # The loader skips data. The door still checks it, but neither rebuilds its attributes.
          untouched = carried ++ declaredKeys.wrong;
          ws = mapAttrs (
            k: c:
            if addressed && elem k tableKeys then
              # S1 (a): the framework-mounted registration table inside an aspect: carried, never
              # entered (its closures are registrations already).
              leaf c
            else if k == "includes" then
              includesAt (
                pos
                ++ [ k ]
                ++ (
                  if addressed && !(isList c) && lifted != [ ] then
                    [
                      "contents"
                      0
                    ]
                  else
                    [ ]
                )
              ) c
            else if semantics ? ${k} && (!addressed || category k == "class") then
              classAt (pos ++ [ k ]) c
            # An option whose declared type holds no aspect is for that type to judge, where it is read.
            else if !addressed && elem k plain then
              leaf c
            else if !addressed || category k == null then
              aspectAt (pos ++ [ k ]) c
            else
              dataAt (pos ++ [ k ]) c
          ) (if addressed then v else removeAttrs v untouched);

          derivation = isDerivation v;
          searched = builtins.attrValues ws ++ liftWalks;

          liftWalks = genList (
            n:
            let
              x = elemAt lifted n;
              w = closureAt (if addressed then landing n else x.l.pos) (liftOf x.k x.l);
            in
            # THE MARK (den-hoag-m4ows): a lifted node says at which class key its function was written, as
            # inert data beside its condition and body. In `includes` it is otherwise the node of a function
            # written there, and the two differ where nobody supplies the argument: content of a class that
            # cannot be delivered is refused, an included part gives nothing. gen-aspects reads it; no
            # identifier or identity does.
            w
            // {
              value =
                w.value
                // {
                  writtenAtClassKey = x.k;
                }
                # the definition wrote no list, so this element is no claim on the priority of one
                // (if ws ? includes then { } else { writtenAlone = true; });
            }
          ) (length lifted);

          # A definition that wrote no `includes` and lifts nothing defines none, so it enters no
          # priority contest, as an option a nixpkgs definition leaves unset contributes nothing to it.
          # The loader writes the key wherever a class key is, so the key set never waits on a class
          # value, and the empty `mkMerge` there discharges to no definition. The door's output is read
          # as it stands where it is one aspect's only body, so the key is left out there; the door has
          # already forced every lift before it returns (`found`), so that adds no strictness.

        in
        {
          # A derivation is not searched. In the door's output it would then be carried and served in silence,
          # so it is refused there by name.
          found = if derivation then [ ] else builtins.concatMap (w: w.found) searched;
          bad =
            if !derivation then
              builtins.concatMap (w: w.bad) searched
            else if addressed then
              [
                {
                  inherit pos;
                  why = "a derivation at an aspect position, under a key that is no class and no declared data key (a package goes into a class's content, `meta` or a declared data key)";
                }
              ]
            else
              [ ];
          value =
            # Rebuilding name would erase the position by which two sightings share a class.
            v
            // mapAttrs (_: w: w.value) (if addressed then removeAttrs ws untouched else ws)
            // (
              if declaredKeys.right == [ ] || addressed && !(ws ? includes) && liftWalks == [ ] then
                { }
              else
                {
                  includes =
                    let
                      base = if ws ? includes then ws.includes.value else [ ];
                      extra = map (w: w.value) liftWalks;
                    in
                    if !(ws ? includes) && liftWalks == [ ] then
                      merge.mkMerge [ ]
                    else if extra == [ ] then
                      base
                    # the door's output is its node's only body, so a plain list there is in no
                    # contest and keeps the shape its scope positions address (`landing`)
                    else if
                      merge ? liftedMerge
                      && ((mode.retainsLifts or false) || (mode.strict or false))
                      && !(addressed && isList (v.includes or [ ]))
                    then
                      merge.liftedMerge (ws ? includes) base extra
                    else if isList base then
                      base ++ extra
                    else
                      # a wrapped `includes` (`mkIf c [ … ]`): the lifted nodes land as their own,
                      # unconditional definition beside it
                      merge.mkMerge [
                        base
                        extra
                      ];
                }
            );
        };
    in
    {
      inherit
        aspectAt
        collectionAt
        configAt
        guardResultAt
        listAt
        wrapperAt
        ;
    };
in
{
  inherit
    walk
    addressKey
    prefixKeys
    siteKeys
    isAddress
    isSite
    filedUnder
    viewOf
    tableAt
    tableAtOf
    registrations
    mountKey
    mountsOf
    patternOf
    ruleReads
    conditionOf
    isCallable
    isRule
    overrides
    publishedOf
    ruleKey
    leaf
    combine
    wrapperAt
    ;
}
