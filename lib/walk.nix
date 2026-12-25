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
    concatMap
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
      # reached only when `readable`, and walk reads only its `kind` and `ellipsis`, so prelude's one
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
    else if open then
      {
        kind = "open";
        formals = { };
        required = [ ];
        reads = null;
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

  # The door node's condition (design Section 3 (c)): `has` over the required formals, `always` else.
  conditionOf = p: if p.kind == "formals" then tm.all (map tm.has p.required) else tm.always;

  isCallable = v: isFunction v || (isAttrs v && v ? __functor);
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
      w
      // {
        value = v // {
          content = w.value;
        };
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
      # A guard carrier is a node through its typed positions, which gen-aspects publishes
      # (`carrierPositions`: plain data, `null` for any other value): what those are, and which of them the
      # plain definitions themselves exclude, is decided there alone. Its own table is empty, since its door
      # nodes are load-time records the root holds, and every `includes` element is the home of its tables. The
      # view is a load-time one and over-approximates: an element whose priority loses to the fired content is
      # still registered, while the served value is T4's. Whether a fired content beats a priority is a
      # fire-time fact. For a closure guard that is the merge-marker spec's F4(b), "Accepted WITH the ruling:
      # the declared opaque-pre-discharge limit"; for a record guard, the guard-carrier ruling, "A load-time
      # choice must hold for every fired content".
      # A guard leaf is told by gen-aspects' published accessor, never by reading its marker key (R12 rule V).
      isCarrier = v: aspects.carrierPositions v != null;
      isNode = v: isCarrier v || (isAttrs v && !(aspects.isGuardLeaf v) && v ? ${t});
      nested = k: k != t && k != "includes" && aspects.keyCategory cnf k == null;
      nodeView =
        v:
        if isCarrier v then
          positionView (aspects.carrierPositions v)
        else
          {
            # an aspect no type merged holds what the loader handed over and no registration
            own = v.${t}.records or { };
            keys = mapAttrs (k: x: if nested k && isNode x then nodeView x else null) v;
            includes = includesView v.includes or null;
          };
      positionView = p: {
        own = { };
        keys = mapAttrs (_: positionView) p.nested;
        includes = includesView p.includes;
        # a module function's closures register in the module it returned: those tables, one index of them, are
        # where `tableAt` looks once no table on the closure's position holds it, before any `includes` list. The
        # carrier's own table stays empty, and a load-time lookup applies no function
        returned = builtins.zipAttrsWith (_: rs: rs) (
          map (b: b.${t}.records) (filter (b: b ? ${t} && b.${t} ? records) p.returned)
        );
      };
      includesView =
        l:
        let
          els = filter isNode (if isList l then l else [ ]);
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
    in
    mapAttrs (_: a: if isNode a then nodeView a else null) c;

  # Every record registered under `id` in a view (`viewOf`), read along `pos`, the position the closure
  # was written at. Each step moves as the merged value does: an aspect name or a nested key to that
  # aspect, `includes` to every aspect element of the list (an element's index is its definition's,
  # never its merged position), and a step the merged value does not hold (a list index, a wrapper's
  # `merge`, a class key) stays. Each aspect reached is asked for `id` once; past an `includes` list
  # holding `id`, only the elements holding it are followed, and past one holding none, every element.
  # A module function's closures register in the table of the aspect the module system applied it in.
  # That is the aspect it was written at. Beside a guard that aspect is a carrier, whose own table is empty,
  # and what the function registered is in the view's `returned` (`viewOf`): so where no table on `pos` holds
  # `id`, the aspects reached are asked, the deepest first, each for its `returned` and then for its `includes`
  # elements, and the first that holds `id` answers. An aspect among them that throws cannot tell: it is passed over, and
  # asked again only where no other holds `id`, so its error is the answer then. A lookup forces the aspects along `pos` and the `includes` lists on it, and an aspect's
  # `includes` off it only when the closure's own function sits there. `tableAtOf true` is the lookup
  # for a load-time id, whose record the root holds: it reads only the tables `pos` names, with no
  # coerced home, and past an `includes` list holding no record of `id` it follows no element.
  # A closure a module function returned under a condition registers in the table that condition names (`places`: the
  # sites `id` can stand under), so a lookup asks the conditions on its own position and no other. No load-time id
  # stands in one.
  tableAt = tableAtOf false;
  tableAtOf =
    loadTime: places: view: pos: id:
    let
      inTable =
        table:
        if table ? ${id} then
          [ table.${id} ]
        else if loadTime then
          [ ]
        else
          concatMap (p: if table ? ${p} then inTable table.${p} else [ ]) places;
      own = concatMap (v: inTable v.own);
      held =
        v:
        let
          index = v.includes.held;
          tables = v.returned or { };
          returned =
            tables.${id}
              or (if loadTime then [ ] else concatMap (p: concatMap inTable (tables.${p} or [ ])) places);
        in
        if returned != [ ] then
          map (r: {
            inherit r;
            view = tableless;
          }) returned
        else if index ? ${id} then
          index.${id}
        else if loadTime then
          [ ]
        else
          concatMap (
            p:
            concatMap (
              h:
              map (r: {
                inherit r;
                inherit (h) view;
              }) (inTable h.r)
            ) (index.${p} or [ ])
          ) places;
      # a returned module's place in the walk: its records are told, and nothing stands below it
      tableless = {
        own = { };
        keys = { };
        includes = {
          views = [ ];
          held = { };
        };
      };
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
        ask: i:
        if i < 0 then
          [ ]
        else
          let
            hs = ask (elemAt reached i);
          in
          if hs != [ ] then map (h: h.r) hs else coerced ask (i - 1);
      readable =
        v:
        let
          hs = builtins.tryEval (held v);
        in
        if hs.success then hs.value else [ ];
      last = length reached - 1;
      told = coerced readable last;
    in
    if pos == [ ] || start == null then
      [ ]
    else if found != [ ] || loadTime then
      found
    else if told != [ ] then
      told
    else
      coerced held last;

  # Every identifier a root table registers (the `lambdas` the framework reads): the loader's records in
  # the root's site tables, and every record in every aspect table the root's collections reach, once each. An
  # instrument's read, never the door's: it forces every aspect, and so every condition on the way.
  # The records under one identifier unite by the door's rule (`==`), and differing ones are refused by
  # name: a record that names its own key passes the mount's check, so this is where it is caught.
  registrations =
    l:
    let
      # a table's records, those under a condition among them (`tableAtOf`)
      listed =
        table:
        concatMap (
          k:
          if isSite k then
            listed table.${k}
          else
            [
              {
                name = k;
                value = table.${k};
              }
            ]
        ) (attrNames table);
      ids =
        v:
        listed v.own
        ++ concatLists (
          builtins.attrValues (mapAttrs (k: concatMap (r: listed { ${k} = r; })) (v.returned or { }))
        )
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
      dup = filter (k: builtins.any (r: r ? differing || r != head byId.${k}) byId.${k}) (attrNames byId);
    in
    if dup != [ ] then
      throw "gen-rules.registrations: duplicate-registration: ${builtins.toJSON dup} are registered by records that differ"
    else
      attrNames byId;

  # S1 arm (a): the names under which `cnf.aspectModules` mounts gen-rules' registration table inside the
  # aspect submodule (`lambdasMount`). Read here, from the cnf both sites hand the walk, so the loader and
  # the door carry the same key by construction.
  mountKey = aspects.tableMount;
  mountsOf =
    cnf:
    map (m: head (attrNames m.options)) (
      filter (m: isAttrs m && (m.key or null) == mountKey) (cnf.aspectModules or [ ])
    );

  # mode = { cnf; declared; idOf = pos: pattern: id; node = condition: refTerm: pattern: value; }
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
          {
            # At the loader the refusal is thrown at its position (forced only when that position
            # is read); in the door's output it is the codomain refusal's witness.
            value =
              if mode.strict or false then
                f
              else
                throw "gen-rules.defunctionalize: ${mode.where or ""} at ${builtins.toJSON pos}: a function whose pattern cannot be read (a primop, or a functor whose __functor is not a lambda); write a closure with a formals pattern, an open pattern or `{ }:`";
            found = [ ];
            bad = [
              {
                inherit pos;
                why = "a function whose pattern cannot be read (a primop, or a functor whose __functor is not a lambda)";
              }
            ];
          }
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

      # A property over aspect content. In a module function's result (`mode.discharges`) the closures under a condition
      # are one entry of `found`, `{ place; found; }`: their own table, named by the condition's position. So listing the
      # function's table asks no condition, and the condition is asked before what stands under it is opened, by a lookup
      # that goes there. One that fails leaves nothing to register. The loader's own walk asks no condition.
      underAt =
        pos: v: k:
        let
          w = wrapperAt pos v k;
        in
        if mode.discharges or false && v._type == "if" then
          w
          // {
            found = [
              {
                place = pos;
                found = if v.condition then w.found else [ ];
              }
            ];
            bad = if v.condition then w.bad else [ ];
          }
        else
          w;

      # What a module function returned says so on each property over the aspect's own positions (gen-aspects
      # `returnedMark`), for the one reader that ranks without it (lib/guard.nix `foldIncludes`).
      returnedOne = if mode.returned or false then { ${aspects.returnedMark} = true; } else { };
      propertyAt =
        pos: v: k:
        let
          w = underAt pos v k;
        in
        if mode.returned or false then w // { value = w.value // returnedOne; } else w;

      # A POSITION BELOW NESTED KEYS is kept as steps `up` to where its list was last written, and its own list is built
      # once, where a closure asks for it: a list built from its parent's copies it at every level, quadratic in the
      # depth. `key` counts the steps.
      placeOf = pos: {
        key = 0;
        inherit pos;
      };
      stepTo = up: seg: {
        key = up.key + 1;
        inherit up seg;
        pos = (if up ? up then posOf up else up.pos) ++ [ seg ];
      };
      upOf = { up, ... }: [ up ];
      posOf =
        up:
        let
          cells = builtins.genericClosure {
            startSet = [ up ];
            operator = c: if c ? up then upOf c else [ ];
          };
          n = length cells - 1;
        in
        (elemAt cells n).pos ++ genList (i: (elemAt cells (n - 1 - i)).seg) n;
      aspectAt = pos: aspectBelow (placeOf pos);
      aspectBelow =
        place: v:
        if isFunction v then
          # A module function at an aspect position is NOT entered (design Section 3 (b)): where the
          # framework mounts the table in the aspect submodule (S1 arm (a)), it is wrapped so that its
          # result passes the same lowering when gen-merge applies it. The door's `moduleFn` checks the
          # result instead, refusing a closure in it by name (apply.nix `mkApply`); without one it is
          # carried.
          if isModuleFn v then
            if mode ? moduleFn then
              {
                value = mode.moduleFn place.pos v;
                found = [ ];
                bad = [ ];
              }
            else
              leaf v
          else
            closureAt place.pos v
        else if isAttrs v && v ? __functor then
          # den v1's `__functor` aspect form is the framework's vocabulary (design open item 9): the
          # loader carries it unlowered; in the door's output it is a function gen-aspects would hold.
          if mode.strict or false then
            {
              value = v;
              found = [ ];
              bad = [
                {
                  inherit (place) pos;
                  why = "a `__functor` record at an aspect position (design open item 9: the framework's vocabulary)";
                }
              ];
            }
          else
            leaf v
        else if aspects.isGuardLeaf v || (isAttrs v && v ? __bodyTerm) then
          leaf v
        else if isAttrs v && v ? _type then
          if carries && (v._type == "override" || v._type == "order") then
            # the option takes this property off, and reads what is left as the aspect's configuration
            let
              w = contentAt (place.pos ++ [ "content" ]) v.content;
              # an order below the priority is taken off too, so it stays outermost: a merge around it would have none
              # of its own, and the order be read as a key of the aspect
              under =
                w:
                if w.lifted != null && w.value ? _type && w.value._type == "order" then
                  w.value
                  // {
                    content = under {
                      value = w.value.content;
                      lifted = w.lifted.content;
                    };
                  }
                else
                  withLifted w;
            in
            w // { value = v // { content = under w; } // returnedOne; }
          else
            propertyAt place.pos v aspectAt
        else if isAttrs v then
          (
            let
              w = attrsBelow place v;
            in
            if w.lifted == null then w else w // { value = withLifted w; }
          )
        else
          leaf v;

      # THE LIFTED NODES of an aspect's own definitions are handed over beside its `includes`, in the
      # `handed` field of the mounted table. A property over the aspect's CONFIGURATION is pushed down to every key, so a priority there would rank
      # them again: `contentAt` lowers a configuration and returns them in `lifted`, unplaced, under the properties
      # they were written under, as data; `withLifted` puts them beside the configuration.
      table = if tableKeys == [ ] then null else head tableKeys;
      carries = !(mode.strict or false) && table != null;
      contentAt =
        pos: v:
        if isAttrs v && !(v ? __functor) && !(aspects.isGuardLeaf v) && !(v ? __bodyTerm) then
          if !(v ? _type) then
            attrsAt pos v
          else if v._type == "merge" then
            (
              let
                ws = genList (
                  i:
                  contentAt (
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
                value = v // { contents = map (w: w.value) ws; } // returnedOne;
                lifted = v // {
                  contents = map (w: w.lifted) (filter (w: w.lifted != null) ws);
                };
              }
            )
          else if
            elem v._type [
              "if"
              "override"
              "order"
            ]
          then
            (
              let
                w = contentAt (pos ++ [ "content" ]) v.content;
              in
              w
              // (
                # asked where the closures under it are looked up, never to name the result's keys (`underAt`)
                if mode.discharges or false && v._type == "if" then
                  {
                    found = [
                      {
                        place = pos;
                        found = if v.condition then w.found else [ ];
                      }
                    ];
                    bad = if v.condition then w.bad else [ ];
                  }
                else
                  { }
              )
              // {
                value = v // { content = w.value; } // returnedOne;
                lifted = if w.lifted == null then null else v // { content = w.lifted; };
              }
            )
          else
            leaf v // { lifted = null; }
        else
          aspectAt pos v // { lifted = null; };
      withLifted =
        w:
        let
          handed = {
            handed = [ w.lifted ];
          };
          own = {
            ${table} = handed;
          };
        in
        if w.lifted == null then
          w.value
        else if !(w.value ? _type) then
          w.value
          // {
            ${table} =
              if !(w.value ? ${table}) then
                handed
              else if isAttrs w.value.${table} && !(w.value.${table} ? _type) then
                w.value.${table} // handed
              else
                merge.mkMerge [
                  w.value.${table}
                  handed
                ];
          }
        else if w.value._type == "merge" then
          w.value // { contents = w.value.contents ++ [ own ]; }
        else if w.value._type == "if" then
          w.value
          // {
            content = withLifted {
              value = w.value.content;
              lifted = w.lifted.content;
            };
          }
        else
          merge.mkMerge [
            w.value
            own
          ];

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
          combine (builtins.attrValues ws)
          // {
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
        else if isAttrs v then
          let
            ws = mapAttrs (k: dataAt (pos ++ [ k ])) v;
          in
          combine (builtins.attrValues ws) // { inherit (leaf v) value; }
        else if isList v then
          combine (genList (i: dataAt (pos ++ [ i ]) (elemAt v i)) (length v)) // { inherit (leaf v) value; }
        else
          leaf v;

      # `def` holds the list `v`
      includesAt =
        def: pos: v:
        if isAttrs v && v ? _type then
          propertyAt pos v (includesAt def)
        else if isList v then
          listAt pos (if mode.strict or false then aspects.arriving def v else v)
        else if mode.strict or false then
          dataAt pos v
        else
          leaf v;

      listAt =
        pos: xs:
        let
          # an element is an aspect of its own
          elementAt = if mode ? returned then (walk (removeAttrs mode [ "returned" ])).aspectAt else aspectAt;
          ws = genList (i: elementAt (pos ++ [ i ]) (elemAt xs i)) (length xs);
        in
        combine ws // { value = map (w: w.value) ws; };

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
                  throw "gen-rules.defunctionalize: ${mode.where or ""} at ${builtins.toJSON pos}: ${why}; write the closure at an aspect position (`includes`), with the property on the definition it ranks there";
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
        else
          classLeafAt pos v;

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
          fnLike = isCallable v && (coords != [ ] || !(isModuleFn v));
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
              { key = "gen-rules.slot:${mode.idOf pos p}"; }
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
      # `{ C }: { <class> = <f with C applied, M kept>; }` (gate v2 G3): a door node in
      # `includes`. The class value is aspect content whatever formals remain, so a coordinate-only f
      # (M empty, not a module function of `cnf.moduleArgs` [gate v1 Q7]) lifts as any other does. A
      # class-key `mkIf` the closure was written under wraps the class value (`l.wrap`).
      liftOf =
        mark: k: l:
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
          __functor =
            _: ctx:
            {
              ${k} = l.wrap {
                __lift = "gen-rules.slot:${mode.idOf l.pos l.pattern}";
                __functionArgs = margs;
                __functor = _: m: l.fn (give (m // coordsOf ctx));
              };
            }
            # one fired inside the output that holds it keeps its mark (`attrsAt`)
            // (
              if mode.strict or false && table != null then
                { ${table}.mark = "${mark} ${builtins.toJSON (attrNames (coordsOf ctx))}"; }
              else
                { }
            );
        };

      # In the door's output (mode.strict) a closure's position is the address it stands at in the
      # lowered output, which the door's scope is keyed by (design Section 3 (f), G5) and gen-aspects
      # reads back there; at the loader it is the declaration's site, where the closure was written
      # (Section 3 (d)). The two differ only where a lift moves a definition: the lifted node stands in
      # `includes`, after the aspect's own elements, and a wrapped `includes` beside it stands inside
      # the merge the lift adds (`contents` 0, the lifted nodes `contents` 1).
      attrsAt = pos: attrsBelow (placeOf pos);
      attrsBelow =
        place: v:
        let
          addressed = mode.strict or false;
          inc =
            if addressed && isList (v.includes or null) then
              aspects.arriving v v.includes
            else
              v.includes or [ ];
          lifted = builtins.concatMap (k: map (l: { inherit k l; }) ws.${k}.lifts) classKeys;
          landing =
            n:
            if isList inc then
              place.pos
              ++ [
                "includes"
                (length inc + n)
              ]
            else
              place.pos
              ++ [
                "includes"
                "contents"
                1
                n
              ];
          ws = mapAttrs (
            k: c:
            let
              cat = category k;
            in
            if elem k tableKeys then
              # S1 (a): the framework-mounted registration table inside an aspect: carried, never
              # entered (its closures are registrations already).
              leaf c
            else if k == "includes" then
              includesAt v (
                place.pos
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
            else if cat == "class" then
              classAt (place.pos ++ [ k ]) c
            else if cat == null then
              aspectBelow (stepTo place k) c
            else if mode.strict or false then
              dataAt (place.pos ++ [ k ]) c
            else
              leaf c
          ) v;
          classKeys = filter (k: category k == "class") (attrNames v);
          liftWalks = genList (
            n:
            let
              x = elemAt lifted n;
            in
            closureAt (if addressed then landing n else x.l.pos) (liftOf mark x.k x.l)
          ) (length lifted);
          base = if ws ? includes then ws.includes.value else [ ];
          # in the door's output a lifted node keeps its address in `includes`, marked for the law that folds the output
          # with other definitions (gen-aspects lib/place-lifted.nix `splitMarked`)
          extra = map (
            w: if addressed && isAttrs w.value then w.value // { lifted = mark; } else w.value
          ) liftWalks;
          # in a wrapped `includes` the nodes stand in a list of their own
          mark = if v ? includes && isList inc then "beside" else "alone";
          own = mapAttrs (_: w: w.value) ws;
        in
        combine (builtins.attrValues ws ++ liftWalks)
        // {
          # one definition's lifted nodes and its `includes` as written. An aspect carried by value brings the
          # nodes its own definitions placed, in its list, so what it handed over before is dropped.
          lifted =
            if carries && (classKeys != [ ] || ws ? includes) then
              {
                nodes =
                  genList (
                    n:
                    let
                      w = elemAt liftWalks n;
                      x = elemAt lifted n;
                    in
                    w.value
                    // {
                      slot = (head w.found).id;
                      # the slot it left in its class value, which speaks for it where it cannot be delivered
                      holds = {
                        class = x.k;
                        slot = "gen-rules.slot:${mode.idOf x.l.pos x.l.pattern}";
                        # the coordinates it reads, true where one has a default
                        reads = genAttrs x.l.coords (n: x.l.pattern.formals.${n});
                      };
                    }
                  ) (length liftWalks)
                  # beside a class value taken from another aspect: the definition, for the functions its list brought
                  # (gen-aspects lib/place-lifted.nix `broughtBy`)
                  ++ (
                    if
                      ws ? includes
                      && builtins.any (
                        k: v.${k} ? imports || v.${k} ? key || v.${k} ? _type && aspects.mayHoldSlot v.${k}
                      ) classKeys
                    then
                      [
                        {
                          brought = v;
                          at = mode.idOf place.pos { reads = null; };
                        }
                      ]
                    else
                      [ ]
                  );
              }
              // (if ws ? includes then { includes = base; } else { })
            else
              null;
          value =
            (
              if table != null && v ? ${table} && isAttrs v.${table} && v.${table} ? handed then
                # a finished aspect, taken by value, with what it handed over (gen-aspects lib/place-lifted.nix `listedBack`)
                own
                // {
                  ${table} = removeAttrs v.${table} [ "handed" ] // {
                    taken = v.${table}.taken or v.${table}.handed;
                  };
                }
              else
                own
            )
            // (
              if classKeys == [ ] || carries || (addressed && extra == [ ] && !(ws ? includes)) then
                { }
              else
                {
                  includes =
                    if extra == [ ] then
                      base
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
        contentAt
        collectionAt
        listAt
        wrapperAt
        ;
    };
in
{
  inherit
    walk
    genAttrs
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
    conditionOf
    isCallable
    leaf
    combine
    wrapperAt
    ;
}
