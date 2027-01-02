# The lowering at the framework's loader (design Section 3 (b)–(d), Section 4 "one lowering, run at two
# sites"). Reynolds 1972 §6: each closure written at an aspect or rule position becomes a record — a door
# node or door rule whose body is `ref r` — and the closure itself is registered under `r` in `lambdas`,
# the table the one `apply` function interprets. Nothing is applied here.
{
  T,
  aspects,
  merge,
  prelude,
  walk,
}:
let
  W = walk;
  inherit (builtins)
    attrNames
    concatMap
    elemAt
    foldl'
    genList
    head
    isAttrs
    isFunction
    isList
    isPath
    length
    listToAttrs
    mapAttrs
    tail
    toJSON
    unsafeDiscardStringContext
    zipAttrsWith
    ;

  # One table of records, merged identifier by identifier.
  records = merge.lazyAttrsOf merge.raw;

  # A record under an identifier and one under a site (`walk.ruleKey`) never meet as definitions of one
  # name, so two rules at one position are told here, by names and with no header read.
  isPublished = n: builtins.substring 0 8 n == "{\"site\":";
  twiceIn =
    rs:
    let
      published = builtins.filter isPublished (attrNames rs);
      written = listToAttrs (
        map (n: {
          name = W.ruleKey (builtins.fromJSON n).declared.site;
          value = null;
        }) (attrNames (removeAttrs rs published))
      );
    in
    builtins.filter (n: written ? ${n}) published;

  # The registration table: an option gen-rules declares and the framework mounts at a path of its
  # choosing (design Section 3 (c)). It holds one table for each aspect and each rule path a module
  # defines, under that place's site (`siteOf`), a prefix of the site its identifiers name. The keys are
  # names, so a lookup of `r` opens the table of the aspect `r` was written in and no other.
  lambdas = merge.mkOption {
    type = merge.lazyAttrsOf records;
    default = { };
    description = "registered lambdas: declaration site -> registration identifier -> { id; fn; codomain; }";
    # The loader files every record under the site its identifier names, and only the loader writes here.
    # A name that is no site or collection is refused whenever the table is read, by names alone; a record
    # filed under a site it was not written at, when that site's table is.
    apply =
      t:
      let
        stray = builtins.filter (k: !(W.isAddress k)) (attrNames t);
      in
      if stray != [ ] then
        throw "gen-rules.lambdas: the registration table holds ${toJSON stray}, which gen-rules' loader did not file: it holds one table of records per declaration site. Write the closure at an aspect or rule position, and the loader registers it."
      else
        mapAttrs (
          site: rs:
          let
            misfiled = builtins.filter (id: !(filed id)) (attrNames rs);
            filed = W.filedUnder site;
          in
          if W.isSite site && misfiled != [ ] then
            throw "gen-rules.lambdas: the table of ${site} holds ${toJSON misfiled}, whose identifiers name no closure written there. Write the closure at an aspect or rule position, and the loader registers it."
          else if builtins.any isPublished (attrNames rs) && twiceIn rs != [ ] then
            throw "gen-rules.lambdas: duplicate-registration: two rules stand at ${toJSON (twiceIn rs)}, one with a published header: two modules were lowered under one `key`. Give each module its own."
          else
            rs
        ) t;
  };

  # `site` is the closure's declaration identity under the declaration key rule: the module's key, then the
  # position (aspect path, key, list index, fragment). A context-free string (unifying §2.8 domain);
  # string context is discarded because the identifier names a declaration and builds nothing.
  siteOf =
    key: pos:
    unsafeDiscardStringContext (toJSON [
      key
      pos
    ]);
  # The kinds of module key that read as text: a string (or what coerces to one) and an integer. gen-merge
  # takes other kinds too; a site holds any key as its JSON text, where `1` and `"1"` never meet, and a
  # message prints a key of another kind as that text.
  isKey =
    k:
    builtins.isString k || builtins.isInt k || isPath k || isAttrs k && (k ? __toString || k ? outPath);
  whereOf =
    key:
    if builtins.isInt key then
      toString key
    else if isKey key then
      key
    else
      toJSON key;
  idOf =
    key: pos: p:
    let
      r = T.refId {
        declared = {
          site = siteOf key pos;
          inherit (p) reads;
        };
      };
    in
    if r ? right then
      r.right
    else
      throw "gen-rules.defunctionalize: ${r.left.code}: ${r.left.witness.message}";

  # An inline import with neither a path nor a `key` is keyed by its parent's key and its index,
  # `<parent>` + "#imports." + `<i>` (the positional rule). The separator is spelled by its code
  # point so that no `#` stands inside a string literal, which the purity scan's comment strip relies on.
  anonImport = builtins.fromJSON ''"\u0023imports."'';

  # How gen-merge reads a module, from the lists it publishes (`moduleSyntax`). One with `config` or `options`
  # states its configuration there. In any other the keys of the module system are told from the settings they
  # stand among; `_module` is a setting of the configuration, whatever form it is written in.
  namesOf =
    ns:
    listToAttrs (
      map (name: {
        inherit name;
        value = null;
      }) ns
    );
  structuring = namesOf merge.moduleSyntax.structuring;
  beside = removeAttrs (namesOf merge.moduleSyntax.shorthandMeta) [ "_module" ];
  besideNames = attrNames beside;
  moduleKeys = structuring // beside // { meta = null; };
  # settings and nothing else
  isPlain = m: builtins.intersectAttrs moduleKeys m == { };
  # The properties a whole module may be. gen-merge refuses a value of another `_type`, by name; an order round
  # the configuration of one aspect is the walk's to refuse (`configAt`), which names what stands under it.
  properties = {
    "if" = null;
    merge = null;
    override = null;
    module = null;
  };
  # The modules that a module names. What is no list would end the evaluation where it is read as one.
  namedBy =
    where: m: k:
    let
      xs = m.${k} or [ ];
    in
    if isList xs then
      xs
    else
      throw "gen-rules.defunctionalize: ${where}: `${k}` is a ${builtins.typeOf xs}, and names a list of modules; write `${k} = [ … ]`";
  partsOf =
    where: m:
    if builtins.intersectAttrs structuring m != { } then
      {
        meta = m;
        config = m.config or { };
        imports = namedBy where m "imports";
        # `require` is a name of the other form alone: in this one gen-merge refuses it
        joined = false;
      }
    else
      let
        config = removeAttrs m besideNames;
        meta = removeAttrs (builtins.intersectAttrs beside m) [ "require" ];
      in
      {
        inherit config;
        inherit meta;
        imports = namedBy where m "require" ++ namedBy where m "imports";
        # keys of a module, but for `require`, beside settings
        joined = removeAttrs config [ "meta" ] != { } && (config ? meta || meta != { });
      };

  setAt =
    p: v:
    foldl' (acc: k: { ${k} = acc; }) v (builtins.genList (i: elemAt p (length p - 1 - i)) (length p));

  # Descend to an option path through plain attrsets and property wrappers, and lower there. A wrapper
  # above the path is passed through as one at it is (`walk.wrapperAt`); `pre` collects its steps, so
  # two contents of one `mkMerge` lower at two positions.
  descend =
    pre: path: v: f:
    if path == [ ] then
      f pre v
    else if isAttrs v && v ? _type then
      W.wrapperAt pre v (pre': v': descend pre' path v' f)
    else if isAttrs v && v ? ${head path} then
      let
        w = descend pre (tail path) v.${head path} f;
      in
      w
      // {
        value = v // {
          ${head path} = w.value;
        };
      }
    else
      W.leaf v;

  # A closed mixed door (R5): a missing required field and an unknown one are both refused by name,
  # catchably, through the shared check. The lowering below is its body, unchanged.
  defunctionalize = prelude.door {
    name = "gen-rules.defunctionalize";
    required = [
      "cnf"
      "key"
      "lambdasPath"
    ];
    optional = [
      "declared"
      "aspectPaths"
      "rulePaths"
    ];
  } lower;
  lower =
    {
      cnf,
      declared ? null,
      key,
      lambdasPath,
      aspectPaths ? [ ],
      rulePaths ? [ ],
    }:
    let
      # S1 arm (a): the name the framework mounted the table under inside the aspect submodule, read from
      # the mount itself (`cnf.aspectModules`), the one value the door reads too.
      mounts = W.mountsOf cnf;
      mount =
        if mounts == [ ] then
          null
        else if length mounts == 1 then
          head mounts
        else
          throw "gen-rules.defunctionalize: `cnf.aspectModules` holds ${toString (length mounts)} `lambdasMount` entries (${builtins.concatStringsSep ", " mounts}): a framework mounts gen-rules' registration table once.";
      moduleFnAt =
        k: unread: retainsLifts: pos: f:
        { config, ... }:
        {
          imports = [
            {
              __functionArgs = prelude.functionArgs f;
              __functor =
                _: args:
                resultAt {
                  base = pos;
                  # the applied result is the aspect NODE itself
                  entry = "configAt";
                  # as what it stands in
                  inherit unread;
                  # the aspect a module function was written at keeps its mount's statement
                  aspectPaths = [
                    {
                      path = [ ];
                      inherit retainsLifts;
                    }
                  ];
                  rulePaths = [ ];
                  lambdasPath = [ mount ];
                } k (f args);
            }
          ];
        };
      # Whether `k` is an option that holds no aspect, which the graph of gen-aspects passes over too. The list is built
      # once for all the walks of a loaded module, and only for a key that an aspect module may declare: one that does
      # not say without its arguments, or imports others, may declare any.
      holdsNone =
        k:
        (builtins.any (mayDeclare k) (cnf.aspectModules or [ ]) || facetModules) && builtins.elem k plain;
      mayDeclare = k: m: !(isAttrs m) || m ? __functor || m ? imports || m ? require || m ? options.${k};
      facetModules = builtins.any (e: isAttrs e && e ? module) (
        builtins.attrValues (cnf.keySemantics or { })
      );
      plain = aspects.plainOptions cnf;
      guardMode =
        k:
        {
          inherit cnf declared holdsNone;
          where = whereOf k;
          idOf = idOf k;
          node =
            condition: ref: _:
            aspects.guard condition ref;
        }
        // (
          if mount == null then
            { }
          else
            {
              # The wrapper keeps the function's formals, so `mkIsModuleFn` still classifies it and
              # gen-merge applies it by them; its result is lowered at the aspect it was written at,
              # under the writing module's key, and registers in that aspect's own table. The aspect
              # submodule reads an attrset definition (a functor) as shorthand config, as nixpkgs'
              # submodule does, so the functor is handed over inside a lambda module, gen-aspects'
              # own `_: d.value` idiom.
              moduleFn = pos: f: moduleFnAt k false false pos f;
            }
        );
      # The root reaches every aspect's table through the aspect collection it lives in: one entry per
      # collection, keyed by the collection's path (`walk.addressKey`, never an identifier's spelling),
      # holding the collection's view (`walk.viewOf`). The names are the loader's own paths, so reading
      # the root forces no aspect; the door reads an aspect's table along the registration's own site
      # (`walk.tableAt`), so it forces exactly the positions the merge forces to reach that door node.
      # Keyed, so the module system collects it once however many modules this loader lowered.
      union = {
        key =
          "gen-rules.lambdasMount:"
          + toJSON [
            lambdasPath
            aspectPaths
            mount
          ];
        imports = [
          (
            { config, ... }:
            setAt lambdasPath (
              listToAttrs (
                map (
                  e:
                  let
                    p =
                      if isAttrs e then
                        (
                          if e ? path && isList e.path then
                            e.path
                          else
                            throw "gen-rules.defunctionalize: aspect-path-entry: an `aspectPaths` record entry needs `path`, a list of attribute names"
                        )
                      else
                        e;
                  in
                  {
                    name = W.addressKey p;
                    value = W.viewOf cnf mount (getAt p config);
                  }
                ) aspectPaths
              )
            )
          )
        ];
      };
      # The framework's aspect paths name aspect COLLECTIONS, whose keys are aspect names.
      top = {
        base = [ ];
        entry = "collectionAt";
        inherit aspectPaths rulePaths lambdasPath;
      };
      ruleMode = k: contract: {
        inherit cnf declared;
        where = whereOf k;
        idOf = pos: p: idOf k pos { reads = W.ruleReads p; };
        ruleKey = pos: W.ruleKey (siteOf k pos);
        node = condition: ref: _: {
          when = condition;
          body = ref;
          inherit (contract) emits binds suppresses;
        };
      };
      # At a rule position the value is a list or an attrset of rules; a closure element is a door rule.
      rulesAt =
        m: pos: v:
        let
          w = W.walk m;
          one = p: x: if W.isRule x then w.aspectAt p x else W.leaf x;
        in
        if isList v then
          let
            ws = genList (i: one (pos ++ [ i ]) (elemAt v i)) (length v);
          in
          W.combine ws // { value = map (x: x.value) ws; }
        else if v ? __functor then
          one pos v
        else if isAttrs v && v ? _type then
          w.wrapperAt pos v (rulesAt m)
        else if isAttrs v then
          let
            ws = mapAttrs (n: x: one (pos ++ [ n ]) x) v;
          in
          W.combine (builtins.attrValues ws) // { value = mapAttrs (_: x: x.value) ws; }
        else
          one pos v;

      lowerConfig =
        at: k: c:
        let
          enter = w: if at.entry == "configAt" then w.configAt at else w.${at.entry};
          aspectSteps = map (
            # an entry is a path, or `{ path; retainsLifts; }` (the `rulePaths` record convention): the
            # mount's statement that its type discharges the independent class role; a bare path pays nothing
            e: cfg:
            if isAttrs e then
              if
                !(
                  e ? path
                  && isList e.path
                  && (!(e ? retainsLifts) || builtins.isBool e.retainsLifts)
                  && length (attrNames e) == (if e ? retainsLifts then 2 else 1)
                )
              then
                throw "gen-rules.defunctionalize: aspect-path-entry: an `aspectPaths` entry is a path (a list of attribute names) or `{ path; retainsLifts ? false; }` with `path` a list and `retainsLifts` a Boolean; got ${
                  builtins.toJSON (builtins.mapAttrs (_: v: builtins.typeOf v) e)
                }"
              else
                descend [ ] e.path cfg (
                  pre: v:
                  enter (W.walk (
                    if !(e.retainsLifts or false) then
                      if at.unread or false && mount != null then
                        guardMode k // { moduleFn = moduleFnAt k true false; }
                      else
                        guardMode k
                    else if mount == null then
                      guardMode k // { retainsLifts = true; }
                    else
                      guardMode k
                      // {
                        retainsLifts = true;
                        moduleFn = pos: f: moduleFnAt k (at.unread or false) true pos f;
                      }
                  )) (at.base ++ pre ++ e.path) v
                )
            else
              descend [ ] e cfg (pre: v: enter (W.walk (guardMode k)) (at.base ++ pre ++ e) v)
          ) at.aspectPaths;
          step =
            acc: f:
            let
              w = f acc.value;
            in
            {
              inherit (w) value;
              homes =
                acc.homes
                ++ map (h: h // { codomain = "guard"; }) (
                  if at.entry == "configAt" then [ { inherit (w) found; } ] else w.homes or [ ]
                );
            };
          stepRule =
            acc: r:
            let
              w = descend [ ] r.path acc.value (
                pre: v:
                let
                  pos = pre ++ r.path;
                  ruled = rulesAt (ruleMode k r.contract) pos v;
                in
                {
                  # naming the table reads no rule
                  inherit (ruled) value found bad;
                  homes = [
                    {
                      inherit pos;
                      inherit (ruled) found;
                    }
                  ];
                }
              );
            in
            {
              inherit (w) value;
              homes = acc.homes ++ map (h: h // { codomain = r.contract; }) (w.homes or [ ]);
            };
          afterAspects = foldl' step {
            value = c;
            homes = [ ];
          } aspectSteps;
          done = foldl' stepRule afterAspects at.rulePaths;
          recordsOf =
            hs:
            listToAttrs (
              concatMap (
                h:
                map (x: {
                  name = x.key or x.id;
                  # the record names the identifier it is registered under, the mark of the loader's own
                  # records that an aspect table admits (`lambdasMount`)
                  value = {
                    inherit (x) id fn;
                    inherit (h) codomain;
                  };
                }) h.found
              ) hs
            );
          # the result of a module function registers in the one table of the aspect it is applied in; the
          # root holds a table per place
          regs =
            if at.entry == "configAt" then
              recordsOf done.homes
            else
              zipAttrsWith (_: recordsOf) (map (h: { ${siteOf k h.pos} = h; }) done.homes);
        in
        (merge.mkMerge [
          done.value
          (setAt at.lambdasPath (if at.entry == "configAt" then { ${W.mountKey} = regs; } else regs))
        ]);

      # What a module function returned. It is a module stated as attributes: gen-merge refuses a path or anything
      # else there. A function is refused here: gen-aspects mounts one of an aspect anew, and what that returns
      # would be lost.
      resultAt =
        at: k: r:
        if W.isCallable r then
          throw "gen-rules.defunctionalize: ${whereOf k} at ${toJSON at.base}: a module function returned another function. It is applied once, to the module arguments, and must return the module itself; take every argument in one pattern"
        else if !(isAttrs r) then
          throw "gen-rules.defunctionalize: ${whereOf k} at ${toJSON at.base}: a module function returned ${
            if isPath r then
              "the path ${toString r}, which is no module there; return `{ imports = [ <the path> ]; }`"
            else
              "a value of type ${builtins.typeOf r}; return an attribute set"
          }"
        else if !(r ? _type) && isPlain r then
          { config = lowerConfig at k r; }
        else
          lowerModule at k r;
      lowerModule =
        at: k: m:
        if isPath m then
          let
            l = lowerModule at (toString m) (import m);
            # A file is known by its path, or by the key that it names itself, which a function says once applied.
            named =
              r:
              {
                key = toString m;
                _file = m;
              }
              // r;
          in
          if l ? __functor then
            {
              inherit (l) __functionArgs;
              __functor = _: args: named (l.__functor l args);
            }
          else if isAttrs l then
            named l
          else
            named { imports = [ l ]; }
        else if W.isCallable m && (W.patternOf m).kind != "unreadable" then
          # A top-level module function: wrapped, never applied here; the wrapper keeps its formals,
          # so gen-merge applies it by them (precondition unit 0).
          {
            __functionArgs = (W.patternOf m).formals;
            __functor = _: args: resultAt at k (m args);
          }
        else if
          !(isAttrs m)
          || m ? _type && !(properties ? ${m._type} || m._type == "order" && at.entry == "configAt")
        then
          m
        else if isPlain m then
          if at.entry == "configAt" && m ? _type then
            {
              config = lowerConfig at k m;
              # the file of its definitions, which gen-merge names in a refusal
              _file = "${whereOf k} at ${toJSON at.base}${
                if W.overrides m then
                  ", where an override (`mkForce`, `mkDefault`, `mkOverride`) stands round a whole configuration; write the priority at each key"
                else
                  ""
              }";
            }
          else
            { config = lowerConfig at k m; }
        else
          let
            k' = m.key or k;
            parts = partsOf "${whereOf k} at ${toJSON at.base}" m;
            # a function of the coordinates there, or an override round all of it, is refused (`configAt`)
            own = if parts.joined then at // { unread = true; } else at;
            below = if parts.joined || m ? require then at // { unread = true; } else at;
          in
          parts.meta
          // {
            config = lowerConfig own k' parts.config;
            imports = genList (
              i:
              let
                x = elemAt parts.imports i;
              in
              lowerModule below (
                if isPath x then
                  toString x
                else if builtins.isInt k' || !(isKey k') then
                  # no string to extend, and `1` must not meet `"1"`: the parent's key beside the index
                  [
                    k'
                    "${anonImport}${toString i}"
                  ]
                else
                  "${k'}${anonImport}${toString i}"
              ) x
            ) (length parts.imports);
          };
    in
    if aspectPaths != [ ] && mount == null then
      throw "gen-rules.defunctionalize: `aspectPaths` is set and `cnf.aspectModules` holds no `lambdasMount`: a module function written at an aspect position would be carried unentered, and a closure in its result would reach gen-aspects unlowered (at a class key, delivered with its guard dropped). Mount gen-rules' registration table inside the aspect submodule: put `genRules.lambdasMount \"<name>\"` in `cnf.aspectModules`, and hand that one cnf to `mkAspectSchema`, `defunctionalize` and `mkApply`."
    else if mount != null && !(aspects.mkIsModuleFn cnf ({ config, ... }: { })) then
      throw "gen-rules.defunctionalize: `cnf.aspectModules` mounts gen-rules' registration table, so a module function at an aspect position is handed to gen-aspects inside a `{ config, ... }:` module, and `config` is not in `cnf.moduleArgs`: gen-aspects would read that module as a context closure. Declare `config` in `cnf.moduleArgs` (the module system passes it to every module)."
    else if mount == null then
      lowerModule top key
    else
      m: {
        imports = [
          (lowerModule top key m)
          union
        ];
      };

  # S1 arm (a): the mount. The aspect-submodule module the framework puts in `cnf.aspectModules`; it
  # declares the registration table under `name`, and the walk reads `name` back from the cnf at the
  # loader and at the door alike (`walk.mountsOf`), so the two sites cannot disagree on where it is.
  # Inside the aspect submodule `name` is this table, never a nested aspect: it holds registration
  # records only, and refuses anything else by name.
  lambdasMount =
    name:
    let
      admit =
        t:
        let
          bad = builtins.filter (id: !(isAttrs t.${id} && t.${id} ? fn && t.${id} ? codomain)) (attrNames t);
          # a record the loader made names the identifier it registered it under; one that does not was
          # written by hand, and is refused wherever its table is read (ADR-0025 item 1: refused by
          # name, never dropped). The name is a well-formedness check, not provenance: anyone can write
          # it, so a record that names its key and differs is refused where records unite (the door,
          # `walk.registrations`)
          foreign = builtins.filter (id: (t.${id}.id or null) != id) (attrNames t);
        in
        if bad != [ ] then
          throw "gen-rules.lambdasMount: `${name}` is gen-rules' registration table, mounted inside the aspect submodule, and it holds ${toJSON bad}, which are not registration records (`{ fn; codomain; }`): a nested aspect cannot be named `${name}`. Rename the aspect, or mount the table under another name."
        else if foreign != [ ] then
          throw "gen-rules.lambdasMount: `${name}` holds records under ${toJSON foreign} that gen-rules' loader did not make: an aspect's registration table holds only the records the loader registers for the closures it lowers (each names its identifier), or carries with an aspect returned by reference. Write the closure at an aspect position, and the loader registers it."
        else
          t;
    in
    {
      key = W.mountKey;
      options.${name} = merge.mkOption {
        # The names of the table are the closures that the loader met, and to know them is to search all that a module
        # function returned, also what stands under a condition that is off. So the loader's table stands one step below
        # the option: who opens the option to see whether an aspect stands there (gen-aspects' graph) searches nothing.
        # A finished aspect is a definition too, and holds it so. What was written there by hand is judged at once.
        type = merge.mkOptionType {
          name = "registrations";
          description = "table of registered lambdas";
          check = isAttrs;
          merge =
            loc: defs:
            let
              isTable = d: d.value ? ${W.mountKey};
              byHand = builtins.filter (d: !(isTable d)) defs;
              table = map (d: if isTable d then d // { value = d.value.${W.mountKey}; } else d) defs;
              admitted = ds: admit (merge.mergeDefs loc records ds);
            in
            builtins.seq (if byHand == [ ] then null else admitted byHand) { ${W.mountKey} = admitted table; };
        };
        default.${W.mountKey} = { };
        description = "the loader's own table of an aspect's lambdas, one step below this option: `${W.mountKey}` -> registration identifier -> { id; fn; codomain; }. Read the root table with `registrations`, never this.";
      };
    };

  getAt = p: v: foldl' (acc: k: acc.${k} or { }) v p;

in
{
  inherit
    defunctionalize
    lambdas
    lambdasMount
    siteOf
    ;
}
