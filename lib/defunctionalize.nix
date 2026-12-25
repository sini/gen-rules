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

  fullFormKeys = [
    "config"
    "options"
    "imports"
    "_file"
    "key"
    "disabledModules"
    "meta"
    "freeformType"
    "_class"
  ];
  isFullForm = m: builtins.any (k: m ? ${k}) fullFormKeys;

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
      guardMode =
        k:
        {
          inherit cnf declared;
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
              # The wrapper is a lambda, as the function was: the aspect submodule reads an attrset
              # definition (a functor) as shorthand config. It returns the lowered result ITSELF, never a
              # module importing it, so the result stands at the depth the function was written at. A
              # lambda cannot state another's formals, so each formal the module system did not hand it is
              # read where the module system reads it, `config._module.args`.
              moduleFn =
                pos: f:
                { config, ... }@args:
                lowerModule {
                  base = pos;
                  # the applied result is the aspect NODE itself
                  entry = "contentAt";
                  aspectPaths = [ [ ] ];
                  rulePaths = [ ];
                  lambdasPath = [ mount ];
                } k (f (args // mapAttrs (n: _: args.${n} or config._module.args.${n}) (builtins.functionArgs f)));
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
                map (p: {
                  name = W.addressKey p;
                  value = W.viewOf cnf mount (getAt p config);
                }) aspectPaths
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
        idOf = idOf k;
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
          one = p: x: if W.isCallable x then (W.walk m).aspectAt p x else W.leaf x;
        in
        if isList v then
          let
            ws = genList (i: one (pos ++ [ i ]) (elemAt v i)) (length v);
          in
          W.combine ws // { value = map (x: x.value) ws; }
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
          aspectSteps = map (
            p: cfg:
            descend [ ] p cfg (
              pre: v:
              (W.walk (
                guardMode k
                // (
                  if at.entry == "contentAt" then
                    {
                      discharges = true;
                      returned = true;
                    }
                  else
                    { }
                )
              )).${at.entry}
                (at.base ++ pre ++ p)
                v
            )
          ) at.aspectPaths;
          step =
            acc: f:
            let
              w = f acc.value;
            in
            {
              inherit (w) value;
              lifted = if w.lifted or null == null then acc.lifted else [ w.lifted ];
              homes =
                acc.homes
                ++ map (h: h // { codomain = "guard"; }) (
                  if at.entry == "contentAt" then [ { inherit (w) found; } ] else w.homes or [ ]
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
              inherit (acc) lifted;
              homes = acc.homes ++ map (h: h // { codomain = r.contract; }) (w.homes or [ ]);
            };
          afterAspects = foldl' step {
            value = c;
            lifted = [ ];
            homes = [ ];
          } aspectSteps;
          done = foldl' stepRule afterAspects at.rulePaths;
          recordsOf =
            hs:
            listToAttrs (
              concatMap (
                h:
                map (
                  x:
                  if x ? place then
                    # what stands under a condition: a table of its own, under the condition's site (`walk.underAt`)
                    {
                      name = siteOf k x.place;
                      value = recordsOf [ (h // { inherit (x) found; }) ];
                    }
                  else
                    {
                      name = x.id;
                      # the record names the identifier it is registered under, the mark of the loader's own
                      # records that an aspect table admits (`lambdasMount`)
                      value = {
                        inherit (x) id fn;
                        inherit (h) codomain;
                      };
                    }
                ) h.found
              ) hs
            );
          # the result of a module function registers in the one table of the aspect it is applied in; the
          # root holds a table per place
          regs =
            if at.entry == "contentAt" then
              recordsOf done.homes
            else
              zipAttrsWith (_: recordsOf) (map (h: { ${siteOf k h.pos} = h; }) done.homes);
        in
        (merge.mkMerge [
          done.value
          (setAt at.lambdasPath (if at.entry == "contentAt" then { records = regs; } else regs))
          # a definition of its own, so reading an aspect's `includes` reads no registration's name
          (if done.lifted == [ ] then { } else setAt at.lambdasPath { handed = done.lifted; })
        ]);

      lowerModule =
        at: k: m:
        if isPath m then
          {
            key = toString m;
            _file = m;
            imports = [ (lowerModule at (toString m) (import m)) ];
          }
        else if W.isCallable m && (W.patternOf m).kind != "unreadable" then
          # A top-level module function: wrapped, never applied here; the wrapper keeps its formals,
          # so gen-merge applies it by them (precondition unit 0).
          {
            __functionArgs = (W.patternOf m).formals;
            __functor = _: args: lowerModule at k (m args);
          }
        else if isAttrs m && isFullForm m then
          let
            k' = m.key or k;
          in
          m
          // {
            config = lowerConfig at k' (m.config or { });
            imports = genList (
              i:
              let
                x = elemAt (m.imports or [ ]) i;
              in
              lowerModule at (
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
            ) (length (m.imports or [ ]));
          }
        else if isAttrs m then
          { config = lowerConfig at k m; }
        else
          m;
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

  # One record of an aspect's table. Two module functions of the aspect, or a hand, may each bring a table that holds the
  # identifier. Records that differ are kept as one that says how many it stands for (`differing`): the readers refuse it
  # (`apply.nix` `duplicate-registration`, `walk.registrations`), the door as data, as where the tables stand apart.
  tableRecord = merge.types.defineType {
    name = "gen-rules.record";
    mergeDefs =
      loc: defs:
      if
        length defs > 1
        && builtins.all (d: isAttrs d.value && d.value ? fn) defs
        && builtins.any (d: d.value != (head defs).value) defs
      then
        (head defs).value // { differing = length defs; }
      else
        merge.mergeDefs loc merge.raw defs;
  };
  # an aspect's registrations, from every definition of its table
  tableRecords =
    loc: defs:
    merge.mergeDefs loc (merge.lazyAttrsOf tableRecord) (
      concatMap (
        d:
        (if d.value ? records then [ (d // { value = d.value.records; }) ] else [ ])
        ++ [
          (
            d
            // {
              value = removeAttrs d.value [
                "handed"
                "records"
                "mark"
                "taken"
              ];
            }
          )
        ]
      ) defs
    );
  checkedRecords =
    name: t:
    let
      # A table under a condition's site (`walk.underAt`) is checked where it is read: its condition is asked there.
      places = builtins.filter W.isSite (attrNames t);
      ids = if places == [ ] then attrNames t else attrNames (removeAttrs t places);
      bad = builtins.filter (id: !(isAttrs t.${id} && t.${id} ? fn && t.${id} ? codomain)) ids;
      # a record the loader made names the identifier it registered it under; one that does not was
      # written by hand, and is refused wherever its table is read (ADR-0025 item 1: refused by
      # name, never dropped). The name is a well-formedness check, not provenance: anyone can write
      # it, so a record that names its key and differs is refused where records unite (the door,
      # `walk.registrations`)
      foreign = builtins.filter (id: (t.${id}.id or null) != id) ids;
    in
    if bad != [ ] then
      throw "gen-rules.lambdasMount: `${name}` is gen-rules' registration table, mounted inside the aspect submodule, and it holds ${toJSON bad}, which are not registration records (`{ fn; codomain; }`): a nested aspect cannot be named `${name}`. Rename the aspect, or mount the table under another name."
    else if foreign != [ ] then
      throw "gen-rules.lambdasMount: `${name}` holds records under ${toJSON foreign} that gen-rules' loader did not make: an aspect's registration table holds only the records the loader registers for the closures it lowers (each names its identifier), or carries with an aspect returned by reference. Write the closure at an aspect position, and the loader registers it."
    else if places == [ ] then
      t
    else
      t // W.genAttrs places (p: checkedRecords name t.${p});

  # S1 arm (a): the mount. The aspect-submodule module the framework puts in `cnf.aspectModules`; it
  # declares the registration table under `name`, and the walk reads `name` back from the cnf at the
  # loader and at the door alike (`walk.mountsOf`), so the two sites cannot disagree on where it is.
  # Inside the aspect submodule `name` is this table, never a nested aspect: it holds registration
  # records only, and refuses anything else by name.
  # The table has two fields of its own, `handed` and `records`, and a third, `mark`, that a fired result given as a
  # definition brings and nobody reads there. `handed` is what the loader hands gen-aspects (`walk.nix` `contentAt`,
  # gen-aspects lib/place-lifted.nix), so placing an aspect's lifted nodes reads no registration, not even its name.
  # Any other name was written by hand; it is read with the registrations and refused there, as they are.
  # The checks stand in the fold, not in an `apply`: an option without one is served on gen-merge's short path.
  lambdasMount = name: {
    key = W.mountKey;
    options.${name} = merge.mkOption {
      type = merge.types.defineType {
        name = "gen-rules.table";
        admits = isAttrs;
        mergeDefs = loc: defs: {
          handed =
            if length defs == 1 then
              (head defs).value.handed or [ ]
            else
              concatMap (d: d.value.handed or [ ]) defs;
          records = checkedRecords name (tableRecords loc defs);
        };
      };
      default = { };
      description = "gen-rules' table of an aspect: `records`, registration identifier -> { id; fn; codomain; }, and `handed`, the nodes lifted from its class keys, one entry per definition";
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
