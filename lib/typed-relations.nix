# Typed relational adapter over registries, schema references, and gen-select predicates.
#
# Translates typed schema registries, `kind.refs`, `gen-select` selectors, and field guards into
# plain-data `{ domains; facts; relations; rules; ... }` for `genProgram.relationalProgram` and
# `genProgram.aggregate`. Zero `gen-schema` kinds, zero `gen-select` contexts, and zero closures
# cross into `gen-program`.
{
  algebra,
  program,
  prelude,
  select,
}:
let
  inherit (builtins)
    all
    attrNames
    attrValues
    concatMap
    elem
    elemAt
    filter
    genList
    groupBy
    hasAttr
    head
    isAttrs
    isBool
    isFloat
    isFunction
    isInt
    isList
    isString
    length
    listToAttrs
    substring
    toJSON
    typeOf
    ;

  isVar = a: isAttrs a && a ? var;

  closedRecord =
    who: required: optional: val:
    if !isAttrs val then
      throw "gen-rules.${who}: expected an attrset, got ${typeOf val}"
    else
      prelude.checkOptions "gen-rules.${who}" (required ++ optional) (
        prelude.checkRequired "gen-rules.${who}" required val
      );

  # Schema kind check: carries a mint-backed mark from `gen-algebra` plus `kind`, `refs`, `options`.
  requireSchemaKind =
    who: k:
    if !(isAttrs k && isString (k.kind or null) && k.kind != "") then
      throw "gen-rules.${who}: expected a gen-schema kind value with non-empty `kind` name"
    else if !(algebra.hasMark k) then
      throw "gen-rules.${who}: kind '${k.kind}' carries no mint-backed mark (`gen-algebra.hasMark`); take the kind from `gen-schema`"
    else if !(k ? refs && isAttrs k.refs) || !(k ? options && isAttrs k.options) then
      throw "gen-rules.${who}: kind '${k.kind}' lacks required `refs` or `options` metadata"
    else
      k;

  # Public opaque relation constructors (never parsed from strings).
  kindRelation =
    k:
    let
      sk = requireSchemaKind "kindRelation" k;
    in
    {
      tag = "kind";
      kind = sk.kind;
      mark = algebra.markOf sk;
    };

  refRelation =
    k: field:
    let
      sk = requireSchemaKind "refRelation" k;
    in
    if !isString field || !(sk.refs ? ${field}) then
      throw "gen-rules.refRelation: kind '${sk.kind}' declares no reference field '${toString field}' in `kind.refs`"
    else
      {
        tag = "ref";
        kind = sk.kind;
        mark = algebra.markOf sk;
        inherit field;
      };

  revRelation =
    k: field:
    let
      sk = requireSchemaKind "revRelation" k;
    in
    if !isString field || !(sk.refs ? ${field}) then
      throw "gen-rules.revRelation: kind '${sk.kind}' declares no reference field '${toString field}' in `kind.refs`"
    else
      {
        tag = "rev";
        kind = sk.kind;
        mark = algebra.markOf sk;
        inherit field;
      };

  relTagKey = rel: if isString rel then "s:" + rel else "a:" + toJSON rel;

  # Determine container shape of a `gen-schema` `kind.refs.<field>.type` entry.
  refContainerOf =
    t:
    if !isAttrs t then
      "scalar"
    else if (t.name or "") == "nullOr" && isAttrs (t.nestedTypes.elemType or null) then
      refContainerOf t.nestedTypes.elemType
    else if
      (t.isSetOf or false) || (t.name or "") == "listOf" || (substring 0 6 (t.name or "") == "setOf(")
    then
      "list"
    else if (t.name or "") == "attrsOf" || (t.name or "") == "lazyAttrsOf" then
      "attrs"
    else
      "scalar";

  # Option scalar type name (unwrapping `nullOr`) for static field/literal checks when known.
  optionScalarTypeName =
    t:
    if !isAttrs t then
      null
    else if (t.name or "") == "nullOr" && isAttrs (t.nestedTypes.elemType or null) then
      optionScalarTypeName t.nestedTypes.elemType
    else
      let
        tn = t.name or "";
      in
      if
        elem tn [
          "str"
          "int"
          "bool"
          "float"
        ]
      then
        tn
      else
        null;

  nixTypeMatchesOption =
    optTypeName: v:
    if optTypeName == null || v == null then
      true
    else if optTypeName == "str" then
      isString v
    else if optTypeName == "int" then
      isInt v
    else if optTypeName == "bool" then
      isBool v
    else if optTypeName == "float" then
      isFloat v
    else
      true;

  indexKindRegistry =
    kName: reg:
    let
      entryNames = attrNames reg.entries;
      checkedPairs = map (
        attrKey:
        let
          e = reg.entries.${attrKey};
          id =
            if isAttrs e && isString (e.id_hash or null) && e.id_hash != "" then
              e.id_hash
            else
              throw "gen-rules.typedRelationalProgram: entry '${attrKey}' in registry '${kName}' lacks a valid non-empty `id_hash`";
        in
        {
          name = id;
          value = {
            inherit attrKey id;
            entry = e;
          };
        }
      ) entryNames;
      grouped = groupBy (p: p.name) checkedPairs;
      dups = filter (id: length grouped.${id} > 1) (attrNames grouped);
    in
    if dups != [ ] then
      let
        d = head dups;
        keys = map (p: p.value.attrKey) grouped.${d};
      in
      throw "gen-rules.typedRelationalProgram: duplicate `id_hash` '${d}' in registry '${kName}' shared by entries ${toJSON keys}"
    else
      builtins.mapAttrs (_: xs: (head xs).value.entry) grouped;

  checkCrossKindDisjoint =
    usedRegs: byRegId:
    let
      tagged = concatMap (
        r:
        map (id: {
          inherit id;
          reg = r;
        }) (attrNames byRegId.${r})
      ) usedRegs;
      grouped = groupBy (x: x.id) tagged;
      dups = filter (id: length grouped.${id} > 1) (attrNames grouped);
    in
    if dups != [ ] then
      let
        d = head dups;
        rs = map (x: x.reg) grouped.${d};
      in
      throw "gen-rules.typedRelationalProgram: cross-kind `id_hash` collision '${d}' across registries ${toJSON rs}"
    else
      true;

  validGuardOps = [
    "="
    "!="
    "<"
    "<="
    ">"
    ">="
  ];

  # Comparison with `null`: `null` represents an absent optional field and is neither equal nor
  # unequal to any value; every guard operator (`=`, `!=`, `<`, `<=`, `>`, `>=`) evaluates to `false`
  # when either operand is `null`. Comparing two non-null values of distinct Nix types is refused.
  evalGuardOp =
    op: lv: rv:
    if lv == null || rv == null then
      false
    else if typeOf lv != typeOf rv then
      throw "gen-rules.typedRelationalProgram: guard operator '${op}' cannot compare ${typeOf lv} with ${typeOf rv}"
    else if op == "=" then
      lv == rv
    else if op == "!=" then
      lv != rv
    else if op == "<" then
      lv < rv
    else if op == "<=" then
      lv <= rv
    else if op == ">" then
      lv > rv
    else if op == ">=" then
      lv >= rv
    else
      throw "gen-rules.typedRelationalProgram: unsupported guard operator '${toString op}'";

  typedRelationalProgram =
    prelude.door
      {
        name = "gen-rules.typedRelationalProgram";
        required = [
          "registries"
          "relations"
          "rules"
          "complete"
          "prior"
        ];
        optional = [
          "facts"
          "interpretation"
          "extraDeclarations"
          "aggregate"
        ];
        open = false;
      }
      (
        args:
        let
          inherit (args)
            registries
            relations
            rules
            complete
            prior
            ;
          rawFacts = args.facts or { };
          interpretation = args.interpretation or [ ];
          extraDeclarations = args.extraDeclarations or [ ];
          aggSpec = args.aggregate or null;

          # 1. Validate top-level arguments and registries (closed keys, unique kind per registry).
          _checkTop =
            if !isAttrs registries then
              throw "gen-rules.typedRelationalProgram: `registries` must be an attrset"
            else if !isAttrs relations then
              throw "gen-rules.typedRelationalProgram: `relations` must be an attrset"
            else if !isList rules then
              throw "gen-rules.typedRelationalProgram: `rules` must be a list"
            else if !isBool complete then
              throw "gen-rules.typedRelationalProgram: `complete` must be a boolean"
            else if !isList interpretation then
              throw "gen-rules.typedRelationalProgram: `interpretation` must be a list"
            else if !isList extraDeclarations then
              throw "gen-rules.typedRelationalProgram: `extraDeclarations` must be a list"
            else
              all (
                rName:
                let
                  reg =
                    closedRecord "typedRelationalProgram registry '${rName}'"
                      [
                        "kind"
                        "entries"
                      ]
                      [ ]
                      registries.${rName};
                in
                if !isAttrs reg.entries then
                  throw "gen-rules.typedRelationalProgram: registry '${rName}'.entries must be an attrset"
                else
                  builtins.seq (requireSchemaKind "typedRelationalProgram" reg.kind) true
              ) (attrNames registries);

          regMarkGroups = groupBy (x: x.mark) (
            map (rName: {
              inherit rName;
              mark = algebra.markOf registries.${rName}.kind;
            }) (builtins.seq _checkTop (attrNames registries))
          );

          _checkUniqueMarks = all (
            mark:
            let
              rs = map (x: x.rName) regMarkGroups.${mark};
            in
            if length rs > 1 then
              throw "gen-rules.typedRelationalProgram: multiple registries ${toJSON rs} declare the same kind '${
                registries.${head rs}.kind.kind
              }'; pass one registry per kind"
            else
              true
          ) (attrNames regMarkGroups);

          regByMark = builtins.seq _checkUniqueMarks (
            builtins.mapAttrs (_: xs: (head xs).rName) regMarkGroups
          );

          # Index registries lazily per registry name (only forced for registries touched by rules/facts/agg).
          byRegId = builtins.mapAttrs indexKindRegistry registries;
          regIds = builtins.mapAttrs (_: m: attrNames m) byRegId;

          # Map registered entity id_hash -> registry name across declared registries (for guard `{ id }`).
          findRegOfId =
            id:
            let
              matches = filter (rName: byRegId.${rName} ? ${id}) (attrNames registries);
            in
            if matches == [ ] then
              null
            else if length matches > 1 then
              throw "gen-rules.typedRelationalProgram: entity '${id}' appears in multiple registries ${toJSON matches}"
            else
              head matches;

          # 2. Validate `relations` signatures against declared registries.
          _checkRelations = all (
            name:
            let
              sig = relations.${name};
            in
            if !isString name || name == "" then
              throw "gen-rules.typedRelationalProgram: derived relation name must be a non-empty string"
            else if !isList sig then
              throw "gen-rules.typedRelationalProgram: relation '${name}' signature must be a list of registry names, got ${typeOf sig}"
            else
              all (
                d:
                if isString d && (registries ? ${d}) then
                  true
                else
                  throw "gen-rules.typedRelationalProgram: relation '${name}' references unknown registry '${toString d}' (available: ${toJSON (attrNames registries)})"
              ) sig
          ) (attrNames relations);

          # 3. Validate `facts` (including `agg.facts <reg>`) against declared registries.
          normalizedFacts =
            let
              checkFactSpec =
                relName: spec:
                let
                  _relOk =
                    if isString relName && relName != "" then
                      true
                    else
                      throw "gen-rules.typedRelationalProgram: fact relation name must be a non-empty string";
                  _rec =
                    closedRecord "typedRelationalProgram fact '${toString relName}'"
                      [
                        "signature"
                        "tuples"
                      ]
                      [ "undefined" ]
                      spec;
                  sig = _rec.signature;
                  tuples = _rec.tuples;
                  undefined = _rec.undefined or [ ];
                  _sigOk =
                    if !isList sig then
                      throw "gen-rules.typedRelationalProgram: fact relation '${relName}' `signature` must be a list"
                    else
                      all (
                        d:
                        if isString d && (registries ? ${d}) then
                          true
                        else
                          throw "gen-rules.typedRelationalProgram: fact relation '${relName}' references unknown registry '${toString d}'"
                      ) sig;
                  arity = builtins.seq _sigOk (length sig);
                  checkTupleList =
                    fieldName: xs:
                    if !isList xs then
                      throw "gen-rules.typedRelationalProgram: fact relation '${relName}' `${fieldName}` must be a list"
                    else
                      all (
                        t:
                        if !isList t || length t != arity then
                          throw "gen-rules.typedRelationalProgram: fact relation '${relName}' tuple ${toJSON t} has wrong arity (expected ${toString arity})"
                        else
                          all (
                            i:
                            let
                              id = elemAt t i;
                              regName = elemAt sig i;
                            in
                            if isString id && (byRegId.${regName} ? ${id}) then
                              true
                            else
                              throw "gen-rules.typedRelationalProgram: fact relation '${relName}' tuple element ${toJSON id} is not a registered entity in '${regName}'"
                          ) (genList (i: i) arity)
                      ) xs;
                in
                builtins.seq (_relOk && checkTupleList "tuples" tuples && checkTupleList "undefined" undefined) {
                  relation = relName;
                  signature = sig;
                  inherit tuples undefined;
                };
            in
            if isAttrs rawFacts then
              map (n: checkFactSpec n rawFacts.${n}) (attrNames rawFacts)
            else if isList rawFacts then
              map (
                f:
                let
                  _f =
                    closedRecord "typedRelationalProgram fact"
                      [
                        "relation"
                        "signature"
                        "tuples"
                      ]
                      [ "undefined" ]
                      f;
                in
                checkFactSpec _f.relation (removeAttrs _f [ "relation" ])
              ) rawFacts
            else
              throw "gen-rules.typedRelationalProgram: `facts` must be an attrset or a list, got ${typeOf rawFacts}";

          factSigByKey = listToAttrs (
            map (f: {
              name = relTagKey f.relation;
              value = f.signature;
            }) normalizedFacts
          );

          # 4. Validate `prior` (`null`, `typedRelationalProgram` result, or `gen-program.relationalProgram` result).
          _checkPrior =
            if prior == null then
              true
            else if isAttrs prior && (prior ? _typedMeta || prior ? _relationalMeta) then
              true
            else
              throw "gen-rules.typedRelationalProgram: `prior` must be `null`, a `typedRelationalProgram` result, or a `relationalProgram` result";

          priorIsTyped = builtins.seq _checkPrior (prior != null && prior ? _typedMeta);
          priorSolved =
            if prior == null then
              null
            else if priorIsTyped then
              prior.solved
            else
              prior;
          priorPassIndex = if priorIsTyped then prior._typedMeta.passIndex else -1;
          passIndex = priorPassIndex + 1;

          priorDerivedRels =
            if prior == null then
              { }
            else if priorIsTyped then
              prior._typedMeta.derivedRels
            else
              listToAttrs (
                map (name: {
                  name = relTagKey name;
                  value = prior.signatures.${name};
                }) (attrNames prior.signatures)
              );

          priorInputTuples = if priorIsTyped then prior._typedMeta.inputTuples else { };

          # 5. Collect and validate all tagged input relations (`kindRelation`, `refRelation`, `revRelation`).
          checkTaggedRelShape =
            who: rel:
            let
              _r =
                if !isAttrs rel then
                  throw "gen-rules.${who}: relation must be a string or a tagged relation"
                else
                  closedRecord who [ "tag" "kind" "mark" ] [ "field" ] rel;
            in
            if _r.tag == "kind" then
              closedRecord who [ "tag" "kind" "mark" ] [ ] _r
            else if _r.tag == "ref" || _r.tag == "rev" then
              closedRecord who [ "tag" "kind" "mark" "field" ] [ ] _r
            else
              throw "gen-rules.${who}: unknown tagged relation tag '${toString _r.tag}'";

          rawLitsOfRule =
            r:
            let
              _r =
                closedRecord "typedRelationalProgram rule"
                  [
                    "name"
                    "head"
                    "pos"
                  ]
                  [
                    "neg"
                    "guards"
                    "selects"
                  ]
                  r;
              _nameOk =
                if isString _r.name && _r.name != "" then
                  true
                else
                  throw "gen-rules.typedRelationalProgram: rule `name` must be a non-empty string";
              _posOk =
                if isList _r.pos then
                  true
                else
                  throw "gen-rules.typedRelationalProgram: rule '${_r.name}' `pos` must be a list";
              _negOk =
                if isList (_r.neg or [ ]) then
                  true
                else
                  throw "gen-rules.typedRelationalProgram: rule '${_r.name}' `neg` must be a list";
              _head =
                closedRecord "typedRelationalProgram rule '${_r.name}' head"
                  [
                    "rel"
                    "args"
                  ]
                  [
                    "label"
                    "promote"
                  ]
                  _r.head;
              _body = map (
                l:
                closedRecord "typedRelationalProgram rule '${_r.name}' literal"
                  [
                    "rel"
                    "args"
                  ]
                  [ ]
                  l
              ) (_r.pos ++ (_r.neg or [ ]));
            in
            builtins.seq (_nameOk && _posOk && _negOk) ([ _head ] ++ _body);

          allLits = concatMap rawLitsOfRule (builtins.seq (_checkRelations && _checkUniqueMarks) rules);

          inputRelEntries =
            let
              taggedLits = filter (l: isAttrs l.rel) allLits;
              keyed = map (
                l:
                let
                  _ = checkTaggedRelShape "typedRelationalProgram" l.rel;
                in
                {
                  key = relTagKey l.rel;
                  rel = l.rel;
                }
              ) taggedLits;
              grouped = groupBy (x: x.key) keyed;
            in
            map (k: (head grouped.${k}).rel) (attrNames grouped);

          inputRelSpec =
            rel:
            let
              tag = rel.tag;
              mark = rel.mark;
              fromReg =
                if isString mark && (regByMark ? ${mark}) then
                  regByMark.${mark}
                else
                  throw "gen-rules.typedRelationalProgram: relation ${toJSON rel} does not match any declared registry kind";
            in
            if tag == "kind" then
              {
                inherit rel fromReg;
                sig = [ fromReg ];
              }
            else
              let
                field = rel.field;
                fromKind = registries.${fromReg}.kind;
                refInfo =
                  if isString field && (fromKind.refs ? ${field}) then
                    fromKind.refs.${field}
                  else
                    throw "gen-rules.typedRelationalProgram: kind '${fromKind.kind}' has no reference field '${toString field}'";
                targetKindName = refInfo.refKind or null;
                matchingToRegs = filter (rName: registries.${rName}.kind.kind == targetKindName) (
                  attrNames registries
                );
                toReg =
                  if length matchingToRegs == 1 then
                    head matchingToRegs
                  else
                    throw "gen-rules.typedRelationalProgram: reference '${fromReg}.${field}' targets kind '${toString targetKindName}', which has ${toString (length matchingToRegs)} matching registries";
              in
              {
                inherit
                  rel
                  fromReg
                  toReg
                  field
                  refInfo
                  ;
                sig =
                  if tag == "ref" then
                    [
                      fromReg
                      toReg
                    ]
                  else
                    [
                      toReg
                      fromReg
                    ];
              };

          inputSpecs = map inputRelSpec inputRelEntries;
          inputSigByKey = listToAttrs (
            map (s: {
              name = relTagKey s.rel;
              value = s.sig;
            }) inputSpecs
          );

          allSigs =
            priorDerivedRels
            // factSigByKey
            // inputSigByKey
            // listToAttrs (
              map (name: {
                name = relTagKey name;
                value = relations.${name};
              }) (attrNames relations)
            );

          # 6. Validate `gen-select` selector ASTs against target registry kind & entities.
          validateSelector =
            ruleName: regName: regKind: parentInfo: sel:
            if !isAttrs sel || !(sel ? __sel) then
              throw "gen-rules.typedRelationalProgram: rule '${ruleName}' select must be a `gen-select` selector"
            else
              let
                tag = sel.__sel;
              in
              if tag == "star" then
                true
              else if tag == "attrs" then
                if !isAttrs (sel.a or null) then
                  throw "gen-rules.typedRelationalProgram: rule '${ruleName}' `sel.attrs` requires an attrset"
                else
                  all (
                    k:
                    if !(regKind.options ? ${k}) then
                      throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector references undeclared field '${k}' on kind '${regKind.kind}'"
                    else
                      let
                        optType = optionScalarTypeName (regKind.options.${k}.type or null);
                        val = sel.a.${k};
                      in
                      if nixTypeMatchesOption optType val then
                        true
                      else
                        throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector field '${k}' on kind '${regKind.kind}' expects ${optType}, got ${typeOf val}"
                  ) (attrNames sel.a)
              else if tag == "kind" || tag == "subkind" then
                if (sel.identity or null) == algebra.markOf regKind then
                  true
                else
                  throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector `sel.${tag}` does not match kind '${regKind.kind}' of registry '${regName}'"
              else if tag == "entity" then
                let
                  sk = sel.kind or null;
                  id = sel.id_hash or null;
                in
                if !isAttrs sk || !(algebra.hasMark sk) || algebra.markOf sk != algebra.markOf regKind then
                  throw "gen-rules.typedRelationalProgram: rule '${ruleName}' `sel.node` does not match kind '${regKind.kind}' of registry '${regName}'"
                else if !isString id || !(byRegId.${regName} ? ${id}) then
                  throw "gen-rules.typedRelationalProgram: rule '${ruleName}' `sel.node` references unregistered entity '${toString id}' in registry '${regName}'"
                else
                  true
              else if tag == "and" || tag == "any" then
                if !isList (sel.selectors or null) then
                  throw "gen-rules.typedRelationalProgram: rule '${ruleName}' `sel.${tag}` expects a list of selectors"
                else
                  all (validateSelector ruleName regName regKind parentInfo) sel.selectors
              else if tag == "not" || tag == "has" || tag == "within" then
                validateSelector ruleName regName regKind parentInfo (sel.selector or null)
              else if tag == "parentMatches" then
                if parentInfo == null then
                  throw "gen-rules.typedRelationalProgram: rule '${ruleName}' `sel.parentMatches` requires `parentVar` and `parentField` on the select entry"
                else
                  validateSelector ruleName parentInfo.regName parentInfo.regKind null (sel.selector or null)
              else if tag == "containedAs" then
                isString (sel.label or null)
              else if tag == "when" then
                isFunction (sel.fn or null) || (isAttrs (sel.fn or null) && sel.fn ? __functor)
              else
                throw "gen-rules.typedRelationalProgram: rule '${ruleName}' unsupported selector tag '${toString tag}'";

          # 7. Validate every rule, literal, arg, select, and guard upfront (independent of firing).
          checkTypedRule =
            r:
            let
              _ = rawLitsOfRule r;
              _headNotInput =
                if isAttrs r.head.rel then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' cannot have input relation ${toJSON r.head.rel} as its head"
                else if !(relations ? ${r.head.rel}) then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' head targets undeclared or frozen relation ${toJSON r.head.rel}"
                else
                  true;

              checkArgShape =
                posLabel: a:
                if isVar a then
                  let
                    _a = closedRecord "typedRelationalProgram rule '${r.name}' ${posLabel} var" [ "var" ] [ ] a;
                  in
                  if isString _a.var && _a.var != "" then
                    _a
                  else
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} `var` must be a non-empty string"
                else if isAttrs a && a ? id then
                  let
                    _a = closedRecord "typedRelationalProgram rule '${r.name}' ${posLabel} id" [ "id" ] [ ] a;
                  in
                  if isString _a.id && _a.id != "" then
                    _a
                  else
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} `id` must be a non-empty string"
                else
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} literal arg must be `{ var }` or `{ id }`, got ${typeOf a}";

              checkLit =
                posLabel: lit:
                let
                  rk =
                    if isString lit.rel || isAttrs lit.rel then
                      relTagKey lit.rel
                    else
                      throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} relation must be a string or tagged relation";
                in
                if !(allSigs ? ${rk}) then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} references unknown relation ${toJSON lit.rel}"
                else
                  let
                    sig = allSigs.${rk};
                  in
                  if !isList lit.args || length lit.args != length sig then
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} applies ${toJSON lit.rel} to ${toString (length lit.args)} arg(s), expected arity ${toString (length sig)}"
                  else
                    concatMap (
                      i:
                      let
                        a = checkArgShape posLabel (elemAt lit.args i);
                        regName = elemAt sig i;
                      in
                      if isVar a then
                        [
                          {
                            var = a.var;
                            inherit regName;
                          }
                        ]
                      else if byRegId.${regName} ? ${a.id} then
                        [ ]
                      else
                        throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} entity '${a.id}' is not registered in '${regName}'"
                    ) (genList (i: i) (length sig));

              posBindings = builtins.seq _headNotInput (concatMap (checkLit "pos") r.pos);
              headBindings = checkLit "head" r.head;
              negBindings = concatMap (checkLit "neg") (r.neg or [ ]);
              posVarSet = prelude.genAttrs (map (b: b.var) posBindings) (_: true);

              byVar = groupBy (b: b.var) (posBindings ++ headBindings ++ negBindings);
              varRegs = builtins.mapAttrs (
                v: bs:
                let
                  rs = prelude.unique (map (b: b.regName) bs);
                in
                if length rs != 1 then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' uses variable '${v}' across mismatched registries ${toJSON rs}"
                else
                  head rs
              ) byVar;

              sels =
                let
                  xs = r.selects or [ ];
                in
                if isList xs then
                  xs
                else
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' `selects` must be a list";

              _checkSelects = all (
                s:
                let
                  _s =
                    closedRecord "typedRelationalProgram rule '${r.name}' select"
                      [
                        "var"
                        "selector"
                      ]
                      [
                        "parentVar"
                        "parentField"
                      ]
                      s;
                  _varOk =
                    if isString _s.var && (posVarSet ? ${_s.var}) then
                      true
                    else
                      throw "gen-rules.typedRelationalProgram: rule '${r.name}' has unbound select variable '${toString _s.var}'";
                  regName = builtins.seq _varOk varRegs.${_s.var};
                  regKind = registries.${regName}.kind;
                  hasPv = _s ? parentVar;
                  hasPf = _s ? parentField;
                  parentInfo =
                    if !hasPv && !hasPf then
                      null
                    else if !(hasPv && hasPf) then
                      throw "gen-rules.typedRelationalProgram: rule '${r.name}' select must provide both `parentVar` and `parentField` together"
                    else if !isString _s.parentVar || !(posVarSet ? ${_s.parentVar}) then
                      throw "gen-rules.typedRelationalProgram: rule '${r.name}' select `parentVar` '${toString _s.parentVar}' is unbound"
                    else if !isString _s.parentField || !(regKind.refs ? ${_s.parentField}) then
                      throw "gen-rules.typedRelationalProgram: rule '${r.name}' select `parentField` '${toString _s.parentField}' is not a reference field on kind '${regKind.kind}'"
                    else
                      let
                        pRegName = varRegs.${_s.parentVar};
                        pRegKind = registries.${pRegName}.kind;
                        expectedKind = regKind.refs.${_s.parentField}.refKind or null;
                      in
                      if pRegKind.kind != expectedKind then
                        throw "gen-rules.typedRelationalProgram: rule '${r.name}' select `parentField` '${_s.parentField}' targets kind '${toString expectedKind}', but `parentVar` '${_s.parentVar}' has kind '${pRegKind.kind}'"
                      else
                        {
                          regName = pRegName;
                          regKind = pRegKind;
                        };
                in
                validateSelector r.name regName regKind parentInfo _s.selector
              ) sels;

              guards =
                let
                  xs = r.guards or [ ];
                in
                if isList xs then
                  xs
                else
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' `guards` must be a list";

              classifyOperand =
                opnd:
                if !isAttrs opnd then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard operand must be an attrset (`{ var; field?; }`, `{ id; }`, or `{ lit; }`), got ${typeOf opnd}"
                else if opnd ? var && opnd ? field then
                  let
                    _o =
                      closedRecord "typedRelationalProgram rule '${r.name}' guard operand"
                        [
                          "var"
                          "field"
                        ]
                        [ ]
                        opnd;
                    _vOk =
                      if isString _o.var && (posVarSet ? ${_o.var}) then
                        true
                      else
                        throw "gen-rules.typedRelationalProgram: rule '${r.name}' has unbound guard variable '${toString _o.var}'";
                    regName = builtins.seq _vOk varRegs.${_o.var};
                    k = registries.${regName}.kind;
                  in
                  if !isString _o.field || _o.field == "" then
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard `field` must be a non-empty string"
                  else if k.refs ? ${_o.field} then
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard cannot compare reference field '${_o.field}' on kind '${k.kind}' as a scalar option"
                  else if !(k.options ? ${_o.field}) then
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard references undeclared field '${_o.field}' on kind '${k.kind}'"
                  else
                    {
                      kind = "field";
                      optType = optionScalarTypeName (k.options.${_o.field}.type or null);
                    }
                else if opnd ? var then
                  let
                    _o = closedRecord "typedRelationalProgram rule '${r.name}' guard operand" [ "var" ] [ ] opnd;
                    _vOk =
                      if isString _o.var && (posVarSet ? ${_o.var}) then
                        true
                      else
                        throw "gen-rules.typedRelationalProgram: rule '${r.name}' has unbound guard variable '${toString _o.var}'";
                  in
                  {
                    kind = "entity";
                    regName = builtins.seq _vOk varRegs.${_o.var};
                  }
                else if opnd ? id then
                  let
                    _o = closedRecord "typedRelationalProgram rule '${r.name}' guard operand" [ "id" ] [ ] opnd;
                    regName =
                      if isString _o.id && _o.id != "" then
                        findRegOfId _o.id
                      else
                        throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard `id` must be a non-empty string";
                  in
                  if regName == null then
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard entity '${_o.id}' is not a registered `id_hash` in any registry"
                  else
                    {
                      kind = "entity";
                      inherit regName;
                    }
                else if opnd ? lit then
                  let
                    _o = closedRecord "typedRelationalProgram rule '${r.name}' guard operand" [ "lit" ] [ ] opnd;
                    v = _o.lit;
                  in
                  if v == null || isString v || isInt v || isBool v || isFloat v then
                    {
                      kind = "lit";
                      val = v;
                    }
                  else
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard `lit` must be a scalar (string, int, bool, float, or null), got ${typeOf v}"
                else
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard operand must carry `var`, `id`, or `lit`";

              _checkGuards = all (
                g:
                let
                  _g =
                    closedRecord "typedRelationalProgram rule '${r.name}' guard"
                      [
                        "left"
                        "op"
                        "right"
                      ]
                      [ ]
                      g;
                  _opOk =
                    if isString _g.op && elem _g.op validGuardOps then
                      true
                    else
                      throw "gen-rules.typedRelationalProgram: rule '${r.name}' unsupported guard operator '${toString _g.op}'";
                  lc = builtins.seq _opOk (classifyOperand _g.left);
                  rc = classifyOperand _g.right;
                in
                if lc.kind == "entity" && rc.kind == "entity" then
                  if lc.regName == rc.regName then
                    true
                  else
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard compares entities of different registries '${lc.regName}' and '${rc.regName}'"
                else if
                  (lc.kind == "entity" && rc.kind != "entity") || (rc.kind == "entity" && lc.kind != "entity")
                then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard cannot compare an entity with a scalar field/literal"
                else if lc.kind == "field" && rc.kind == "lit" && !(nixTypeMatchesOption lc.optType rc.val) then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard compares ${lc.optType} field with ${typeOf rc.val}"
                else if rc.kind == "field" && lc.kind == "lit" && !(nixTypeMatchesOption rc.optType lc.val) then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard compares ${rc.optType} field with ${typeOf lc.val}"
                else if
                  lc.kind == "field"
                  && rc.kind == "field"
                  && lc.optType != null
                  && rc.optType != null
                  && lc.optType != rc.optType
                then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard compares ${lc.optType} field with ${rc.optType} field"
                else if
                  lc.kind == "lit"
                  && rc.kind == "lit"
                  && lc.val != null
                  && rc.val != null
                  && typeOf lc.val != typeOf rc.val
                then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard cannot compare ${typeOf lc.val} with ${typeOf rc.val}"
                else
                  true
              ) guards;
            in
            builtins.seq (_checkSelects && _checkGuards) (r // { inherit varRegs; });

          checkedRules = map checkTypedRule rules;

          usedRegs = prelude.unique (
            concatMap (s: s.sig) inputSpecs
            ++ concatMap (f: f.signature) normalizedFacts
            ++ concatMap (name: relations.${name}) (attrNames relations)
          );
          _crossDisjoint = checkCrossKindDisjoint usedRegs byRegId;

          # Build gen-select contexts lazily per (regName, parentField).
          mkSelectCtx =
            rName: pf:
            let
              reg = registries.${rName};
              m = byRegId.${rName};
              ids = regIds.${rName};
            in
            select.adapters.registry.mkContext {
              nodes = ids;
              data = id: m.${id};
              inherit (reg) kind;
              parent =
                id:
                if pf == null then
                  null
                else
                  let
                    p = m.${id}.${pf} or null;
                  in
                  if p == null then null else p.id_hash;
            };

          selectCtxByReg = listToAttrs (
            map (rName: {
              name = rName;
              value = mkSelectCtx rName null;
            }) usedRegs
          );

          # Materialize input relations (`kind`, `ref`, `rev`) from registries, honoring `kind.refs.<field>.type`.
          extractRefPairs =
            s:
            let
              fromMap = byRegId.${s.fromReg};
              toMap = byRegId.${s.toReg};
              container = refContainerOf (s.refInfo.type or null);
              checkOne =
                srcId: target:
                if !(isAttrs target && isString (target.id_hash or null)) then
                  throw "gen-rules.typedRelationalProgram: ref '${s.fromReg}.${s.field}' on '${srcId}' is not a canonical gen-schema instance with `id_hash`"
                else if !(toMap ? ${target.id_hash}) then
                  throw "gen-rules.typedRelationalProgram: ref '${s.fromReg}.${s.field}' on '${srcId}' points to '${target.id_hash}', which is not in registry '${s.toReg}'"
                else
                  [
                    srcId
                    target.id_hash
                  ];
            in
            concatMap (
              srcId:
              let
                entry = fromMap.${srcId};
                raw =
                  if hasAttr s.field entry then
                    entry.${s.field}
                  else
                    throw "gen-rules.typedRelationalProgram: ref '${s.fromReg}.${s.field}' missing on '${srcId}'";
              in
              if raw == null then
                [ ]
              else if container == "list" then
                if isList raw then
                  map (checkOne srcId) raw
                else
                  throw "gen-rules.typedRelationalProgram: list/set ref '${s.fromReg}.${s.field}' on '${srcId}' expected a list, got ${typeOf raw}"
              else if container == "attrs" then
                if isAttrs raw && !(raw ? id_hash) then
                  map (checkOne srcId) (attrValues raw)
                else
                  throw "gen-rules.typedRelationalProgram: attrsOf ref '${s.fromReg}.${s.field}' on '${srcId}' expected an attrset of instances, got ${typeOf raw}"
              else
                [ (checkOne srcId raw) ]
            ) regIds.${s.fromReg};

          inputFacts = map (
            s:
            if s.rel.tag == "kind" then
              {
                relation = s.rel;
                signature = s.sig;
                tuples = map (id: [ id ]) regIds.${s.fromReg};
              }
            else if s.rel.tag == "ref" then
              {
                relation = s.rel;
                signature = s.sig;
                tuples = extractRefPairs s;
              }
            else
              {
                relation = s.rel;
                signature = s.sig;
                tuples = map (p: [
                  (elemAt p 1)
                  (elemAt p 0)
                ]) (extractRefPairs s);
              }
          ) inputSpecs;

          # Check B3: if an input relation was already frozen in `prior`, refuse if its tuples changed.
          _checkPriorInputUnchanged = all (
            f:
            let
              rk = relTagKey f.relation;
            in
            if !(priorInputTuples ? ${rk}) then
              true
            else if priorInputTuples.${rk} == f.tuples then
              true
            else
              throw "gen-rules.typedRelationalProgram: registry/reference '${toJSON f.relation}' changed since `prior` (cannot re-seed frozen `prior` relation)"
          ) inputFacts;

          inputFactsByKey = listToAttrs (
            map (f: {
              name = relTagKey f.relation;
              value = f;
            }) inputFacts
          );

          # Lower `selects` and `guards` on each rule into finite plain-data fact relations.
          # Keyed with `passIndex` so repeated rule names across `prior` passes never collide (B2).
          lowerRuleFilters =
            r:
            let
              sels = r.selects or [ ];
              guards = r.guards or [ ];
              selFacts = genList (
                i:
                let
                  s = elemAt sels i;
                  regName = r.varRegs.${s.var};
                  ctx = if s ? parentField then mkSelectCtx regName s.parentField else selectCtxByReg.${regName};
                  rel = {
                    tag = "selectFilter";
                    pass = passIndex;
                    rule = r.name;
                    index = i;
                  };
                  tuples = map (id: [ id ]) (filter (id: select.matches s.selector id ctx) regIds.${regName});
                in
                {
                  fact = {
                    relation = rel;
                    signature = [ regName ];
                    inherit tuples;
                  };
                  lit = {
                    inherit rel;
                    args = [ { var = s.var; } ];
                  };
                }
              ) (length sels);

              evalOperand =
                env: opnd:
                if isAttrs opnd && opnd ? var && opnd ? field then
                  byRegId.${r.varRegs.${opnd.var}}.${env.${opnd.var}}.${opnd.field}
                else if isVar opnd then
                  env.${opnd.var}
                else if isAttrs opnd && opnd ? lit then
                  opnd.lit
                else
                  opnd.id;

              # For multi-var guards, narrow each variable's domain via any `pos` input literal
              # binding all of `vars` (e.g. `ref(x, y)` for `x != y`) so binary guards stay O(n).
              envsForVars =
                vars:
                let
                  varSet = prelude.genAttrs vars (_: true);
                  covering = filter (
                    l:
                    let
                      rk = relTagKey l.rel;
                      lVars = map (a: a.var) (filter isVar l.args);
                    in
                    (inputFactsByKey ? ${rk}) && all (v: elem v lVars) vars
                  ) r.pos;
                  bindLit =
                    lit:
                    let
                      tuples = inputFactsByKey.${relTagKey lit.rel}.tuples;
                    in
                    concatMap (
                      t:
                      let
                        env = builtins.foldl' (
                          acc: i:
                          if acc == null then
                            null
                          else
                            let
                              a = elemAt lit.args i;
                              val = elemAt t i;
                            in
                            if !(isVar a) then
                              if a.id == val then acc else null
                            else if !(varSet ? ${a.var}) then
                              acc
                            else if acc ? ${a.var} then
                              if acc.${a.var} == val then acc else null
                            else
                              acc // { ${a.var} = val; }
                        ) { } (genList (i: i) (length lit.args));
                      in
                      if env == null then [ ] else [ env ]
                    ) tuples;
                in
                if length vars >= 2 && covering != [ ] then
                  prelude.unique (bindLit (head covering))
                else
                  builtins.foldl' (
                    envs: v: concatMap (env: map (id: env // { ${v} = id; }) regIds.${r.varRegs.${v}}) envs
                  ) [ { } ] vars;

              guardFacts = genList (
                i:
                let
                  g = elemAt guards i;
                  vars = prelude.unique (
                    (if isVar g.left then [ g.left.var ] else [ ]) ++ (if isVar g.right then [ g.right.var ] else [ ])
                  );
                  sig = map (v: r.varRegs.${v}) vars;
                  rel = {
                    tag = "guardFilter";
                    pass = passIndex;
                    rule = r.name;
                    index = i;
                  };
                  passingEnvs = filter (env: evalGuardOp g.op (evalOperand env g.left) (evalOperand env g.right)) (
                    envsForVars vars
                  );
                  tuples = map (env: map (v: env.${v}) vars) passingEnvs;
                in
                {
                  fact = {
                    relation = rel;
                    signature = sig;
                    inherit tuples;
                  };
                  lit = {
                    inherit rel;
                    args = map (v: { var = v; }) vars;
                  };
                }
              ) (length guards);
            in
            {
              facts = map (x: x.fact) (selFacts ++ guardFacts);
              rule = {
                inherit (r) name head;
                pos = r.pos ++ map (x: x.lit) (selFacts ++ guardFacts);
                neg = r.neg or [ ];
              };
            };

          lowered = map lowerRuleFilters checkedRules;

          allCurrentFacts = builtins.seq (_crossDisjoint && _checkPriorInputUnchanged) (
            normalizedFacts
            ++ filter (f: !(priorInputTuples ? ${relTagKey f.relation})) (
              map (f: {
                inherit (f) relation signature tuples;
              }) inputFacts
            )
            ++ concatMap (x: x.facts) lowered
          );

          domains = listToAttrs (
            map (rName: {
              name = rName;
              value = regIds.${rName};
            }) usedRegs
          );

          solved = program.relationalProgram {
            inherit
              domains
              relations
              complete
              interpretation
              extraDeclarations
              ;
            prior = priorSolved;
            facts = allCurrentFacts;
            rules = map (x: x.rule) lowered;
          };

          # 8. Validate `aggregate` upfront (closed keys, B7 groups, tuple rel/args).
          aggResult =
            if aggSpec == null then
              null
            else
              let
                _aggRec =
                  closedRecord "typedRelationalProgram aggregate"
                    [
                      "groups"
                      "tuples"
                    ]
                    [ "comparison" ]
                    aggSpec;
                _groupsOk =
                  if isList _aggRec.groups then
                    true
                  else
                    throw "gen-rules.typedRelationalProgram: `aggregate.groups` must be a list";
                _tuplesOk =
                  if isList _aggRec.tuples then
                    map (
                      t:
                      let
                        _t =
                          closedRecord "typedRelationalProgram aggregate tuple"
                            [
                              "group"
                              "member"
                              "value"
                            ]
                            [
                              "rel"
                              "args"
                              "atom"
                            ]
                            t;
                      in
                      if _t ? rel then
                        let
                          rk = relTagKey _t.rel;
                          sig =
                            if allSigs ? ${rk} then
                              allSigs.${rk}
                            else
                              throw "gen-rules.typedRelationalProgram: aggregate tuple references unknown relation ${toJSON _t.rel}";
                        in
                        if !isList (_t.args or null) || length _t.args != length sig then
                          throw "gen-rules.typedRelationalProgram: aggregate tuple applies ${toJSON _t.rel} to ${
                            toString (length (_t.args or [ ]))
                          } arg(s), expected ${toString (length sig)}"
                        else if
                          !all (
                            i:
                            let
                              id = elemAt _t.args i;
                              regName = elemAt sig i;
                            in
                            isString id && (byRegId.${regName} ? ${id})
                          ) (genList (i: i) (length sig))
                        then
                          throw "gen-rules.typedRelationalProgram: aggregate tuple ${toJSON _t.args} contains an unregistered entity for ${toJSON _t.rel}"
                        else
                          true
                      else
                        true
                    ) _aggRec.tuples
                  else
                    throw "gen-rules.typedRelationalProgram: `aggregate.tuples` must be a list";
                _cmpOk =
                  if (_aggRec.comparison or null) == null then
                    true
                  else
                    builtins.seq (closedRecord "typedRelationalProgram aggregate comparison"
                      [
                        "measure"
                        "op"
                        "bound"
                      ]
                      [ ]
                      _aggRec.comparison
                    ) true;
                allDisplayKeys = prelude.genAttrs (concatMap (rName: attrNames registries.${rName}.entries) (
                  attrNames registries
                )) (_: true);
                allKnownIds = prelude.genAttrs (concatMap (rName: regIds.${rName}) usedRegs) (_: true);
                tupleGroups = prelude.genAttrs (map (t: t.group) (builtins.seq _tuplesOk _aggRec.tuples)) (_: true);
                _checkGroupIds = all (
                  g:
                  if isString g && (allDisplayKeys ? ${g}) && !(allKnownIds ? ${g}) then
                    throw "gen-rules.typedRelationalProgram: aggregate group '${g}' is a registry display name, not a typed entity `id_hash`"
                  else if !isString g || g == "" || (!(allKnownIds ? ${g}) && !(tupleGroups ? ${g})) then
                    throw "gen-rules.typedRelationalProgram: aggregate group '${toString g}' has no tuples and is not a registered entity"
                  else
                    true
                ) (builtins.seq (_groupsOk && _cmpOk) _aggRec.groups);
              in
              builtins.seq _checkGroupIds (
                program.aggregate (
                  aggSpec
                  // {
                    source = solved;
                  }
                )
              );

          # B12: Validate `atom rel ids` against declared relations, arity, and registered entities.
          checkedAtom =
            rel: ids:
            let
              rk = relTagKey rel;
            in
            if !(allSigs ? ${rk}) then
              throw "gen-rules.typedRelationalProgram.atom: undeclared relation ${toJSON rel}"
            else
              let
                sig = allSigs.${rk};
              in
              if !isList ids || length ids != length sig then
                throw "gen-rules.typedRelationalProgram.atom: relation ${toJSON rel} expects ${toString (length sig)} argument(s), got ${toString (length ids)}"
              else if
                !all (
                  i:
                  let
                    id = elemAt ids i;
                    regName = elemAt sig i;
                  in
                  isString id && (byRegId.${regName} ? ${id})
                ) (genList (i: i) (length sig))
              then
                throw "gen-rules.typedRelationalProgram.atom: relation ${toJSON rel} tuple ${toJSON ids} contains an unregistered entity"
              else
                solved.atom rel ids;
        in
        {
          inherit (solved)
            program
            model
            declarations
            declaredCandidates
            domains
            signatures
            interpretation
            ;
          atom = checkedAtom;
          aggregate = aggResult;
          inherit solved;
          _typedMeta = {
            inherit passIndex;
            derivedRels =
              priorDerivedRels
              // factSigByKey
              // listToAttrs (
                map (name: {
                  name = relTagKey name;
                  value = relations.${name};
                }) (attrNames relations)
              );
            inputTuples =
              priorInputTuples
              // listToAttrs (
                map (f: {
                  name = relTagKey f.relation;
                  value = f.tuples;
                }) inputFacts
              );
          };
        }
      );
in
{
  inherit
    kindRelation
    refRelation
    revRelation
    typedRelationalProgram
    ;
}
