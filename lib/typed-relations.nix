# Typed relational adapter over registries, schema references, and gen-select predicates.
#
# Translates typed schema registries, `kind.refs`, `gen-select` selectors, and field guards into
# plain-data `{ domains; facts; relations; rules; ... }` for `genProgram.relationalProgram` and
# `genProgram.aggregate`. Structural checks owned by `genProgram` (arity, unknown relations,
# cross-domain variables, fact/aggregate tuple bounds) are delegated there.
{
  algebra,
  program,
  prelude,
  select,
}:
let
  inherit (builtins)
    all
    any
    attrNames
    attrValues
    concatMap
    elem
    elemAt
    filter
    foldl'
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

  # Unwrap `coercedTo` -> `finalType` (keeping `nullOr` if present) so selector checks test final values.
  optionFinalType =
    t:
    if !isAttrs t then
      t
    else if (t.name or "") == "coercedTo" && isAttrs (t.nestedTypes.finalType or null) then
      optionFinalType t.nestedTypes.finalType
    else if (t.name or "") == "nullOr" && isAttrs (t.nestedTypes.elemType or null) then
      let
        inner = optionFinalType t.nestedTypes.elemType;
      in
      t // { check = v: v == null || (inner.check or (_: true)) v; }
    else
      t;

  isPureNumericType =
    t:
    if !isAttrs t then
      false
    else if (t.name or "") == "nullOr" && isAttrs (t.nestedTypes.elemType or null) then
      isPureNumericType t.nestedTypes.elemType
    else if (t.name or "") == "coercedTo" && isAttrs (t.nestedTypes.finalType or null) then
      isPureNumericType t.nestedTypes.finalType
    else
      elem (t.name or "") [
        "int"
        "float"
        "number"
      ]
      || substring 0 4 (t.name or "") == "int"
      || substring 0 5 (t.name or "") == "float";

  indexKindRegistry =
    kName: reg:
    let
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
      ) (attrNames reg.entries);
      grouped = groupBy (p: p.name) checkedPairs;
      dups = filter (id: length grouped.${id} > 1) (attrNames grouped);
    in
    if dups != [ ] then
      throw "gen-rules.typedRelationalProgram: duplicate `id_hash` '${head dups}' in registry '${kName}' shared by entries ${
        toJSON (map (p: p.value.attrKey) grouped.${head dups})
      }"
    else
      builtins.mapAttrs (_: xs: (head xs).value.entry) grouped;

  validGuardOps = [
    "="
    "!="
    "<"
    "<="
    ">"
    ">="
  ];
  orderGuardOps = [
    "<"
    "<="
    ">"
    ">="
  ];

  # Null operands evaluate to false for every guard operator; mixed-type equality is false/true,
  # while ordering across distinct types is refused.
  evalGuardOp =
    op: lv: rv:
    if lv == null || rv == null then
      false
    else if typeOf lv != typeOf rv then
      if op == "=" then
        false
      else if op == "!=" then
        true
      else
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
    else
      lv >= rv;

  hasWhen =
    sel:
    if !isAttrs sel then
      false
    else if sel.__sel or "" == "when" then
      true
    else if sel ? selectors && isList sel.selectors then
      any hasWhen sel.selectors
    else if sel ? selector then
      hasWhen sel.selector
    else
      false;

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

          # 1. Validate prior and merge known registries (R1/R2).
          _checkPrior =
            if prior == null then
              true
            else if isAttrs prior && (prior ? _typedMeta || (prior ? domains && prior ? signatures)) then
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
          passIndex = if priorIsTyped then prior._typedMeta.passIndex + 1 else 0;

          _checkRegsInput =
            if !isAttrs registries then
              throw "gen-rules.typedRelationalProgram: `registries` must be an attrset"
            else if !isAttrs relations then
              throw "gen-rules.typedRelationalProgram: `relations` must be an attrset"
            else if !isList rules then
              throw "gen-rules.typedRelationalProgram: `rules` must be a list"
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

          knownRegs =
            (if priorIsTyped then prior._typedMeta.registries else { })
            // (builtins.seq _checkRegsInput registries);
          knownRegNames = attrNames knownRegs;

          regMarkGroups = groupBy (x: x.mark) (
            map (rName: {
              inherit rName;
              mark = algebra.markOf knownRegs.${rName}.kind;
            }) knownRegNames
          );
          _checkUniqueMarks = all (
            mark:
            let
              rs = map (x: x.rName) regMarkGroups.${mark};
            in
            if length rs > 1 then
              throw "gen-rules.typedRelationalProgram: multiple registries ${toJSON rs} declare the same kind '${knownRegs.${head rs}.kind.kind}'; pass one registry per kind"
            else
              true
          ) (attrNames regMarkGroups);

          regByMark = builtins.seq _checkUniqueMarks (
            builtins.mapAttrs (_: xs: (head xs).rName) regMarkGroups
          );
          byRegId = builtins.mapAttrs indexKindRegistry knownRegs;
          regIds = builtins.mapAttrs (_: m: attrNames m) byRegId;

          findRegOfId =
            id:
            let
              matches = filter (rName: byRegId.${rName} ? ${id}) knownRegNames;
            in
            if matches == [ ] then
              null
            else if length matches > 1 then
              throw "gen-rules.typedRelationalProgram: entity '${id}' appears in multiple registries ${toJSON matches}"
            else
              head matches;

          allKnownIds = prelude.genAttrs (concatMap (rName: regIds.${rName}) knownRegNames) (_: true);
          allDisplayKeys = prelude.genAttrs (concatMap (
            rName: attrNames knownRegs.${rName}.entries
          ) knownRegNames) (_: true);

          # 2. Signatures (R2): prior public signatures + current facts + tagged inputs + relations.
          normalizedFacts =
            let
              mkFact =
                relName: spec:
                let
                  _rec =
                    closedRecord "typedRelationalProgram fact '${toString relName}'"
                      [
                        "signature"
                        "tuples"
                      ]
                      [ "undefined" ]
                      spec;
                in
                {
                  relation = relName;
                  inherit (_rec) signature tuples;
                  undefined = _rec.undefined or [ ];
                };
            in
            if isAttrs rawFacts then
              map (n: mkFact n rawFacts.${n}) (attrNames rawFacts)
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
                mkFact _f.relation (removeAttrs _f [ "relation" ])
              ) rawFacts
            else
              throw "gen-rules.typedRelationalProgram: `facts` must be an attrset or a list, got ${typeOf rawFacts}";

          priorSigs =
            if prior == null then
              { }
            else if priorIsTyped then
              prior._typedMeta.allSigs
            else
              listToAttrs (
                map (name: {
                  name = relTagKey name;
                  value = prior.signatures.${name};
                }) (attrNames prior.signatures)
              );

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
              _head =
                closedRecord "typedRelationalProgram rule '${toString _r.name}' head"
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
                closedRecord "typedRelationalProgram rule '${toString _r.name}' literal"
                  [
                    "rel"
                    "args"
                  ]
                  [ ]
                  l
              ) (_r.pos ++ (_r.neg or [ ]));
            in
            [ _head ] ++ _body;

          allLits = concatMap rawLitsOfRule rules;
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
              fromReg =
                if regByMark ? ${rel.mark} then
                  regByMark.${rel.mark}
                else
                  throw "gen-rules.typedRelationalProgram: relation ${toJSON rel} does not match any declared registry kind";
            in
            if rel.tag == "kind" then
              {
                inherit rel fromReg;
                sig = [ fromReg ];
              }
            else
              let
                fromKind = knownRegs.${fromReg}.kind;
                refInfo =
                  if fromKind.refs ? ${rel.field} then
                    fromKind.refs.${rel.field}
                  else
                    throw "gen-rules.typedRelationalProgram: kind '${fromKind.kind}' has no reference field '${rel.field}'";
                targetKindName = refInfo.refKind or null;
                matchingToRegs = filter (rName: knownRegs.${rName}.kind.kind == targetKindName) knownRegNames;
                toReg =
                  if length matchingToRegs == 1 then
                    head matchingToRegs
                  else
                    throw "gen-rules.typedRelationalProgram: reference '${fromReg}.${rel.field}' targets kind '${toString targetKindName}', which has ${toString (length matchingToRegs)} matching registries";
              in
              {
                inherit
                  rel
                  fromReg
                  toReg
                  refInfo
                  ;
                inherit (rel) field;
                sig =
                  if rel.tag == "ref" then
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

          inputSpecs = builtins.seq (length inputRelEntries) (map inputRelSpec inputRelEntries);
          factSigByKey = listToAttrs (
            map (f: {
              name = relTagKey f.relation;
              value = f.signature;
            }) normalizedFacts
          );
          inputSigByKey = listToAttrs (
            map (s: {
              name = relTagKey s.rel;
              value = s.sig;
            }) inputSpecs
          );
          relSigByKey = listToAttrs (
            map (
              name:
              let
                sig = relations.${name};
                _ok =
                  if isList sig then
                    all (
                      d:
                      if isString d && (knownRegs ? ${d}) then
                        true
                      else
                        throw "gen-rules.typedRelationalProgram: relation '${name}' references unknown registry '${toString d}'"
                    ) sig
                  else
                    throw "gen-rules.typedRelationalProgram: relation '${name}' signature must be a list of registry names";
              in
              builtins.seq _ok {
                name = relTagKey name;
                value = sig;
              }
            ) (attrNames relations)
          );
          allSigs = priorSigs // factSigByKey // inputSigByKey // relSigByKey;

          # 3. R3: Single selector walk with kind in hand.
          checkRefTarget =
            ruleName: toReg: val:
            let
              id = if isAttrs val && isString (val.id_hash or null) then val.id_hash else val;
            in
            if isString id && (byRegId.${toReg} ? ${id}) then
              true
            else
              throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector reference expects an entity or id_hash in '${toReg}', got ${toJSON val}";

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
                    if k == "name" then
                      if isString sel.a.name then
                        true
                      else
                        throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector `name` expects a string"
                    else if regKind.refs ? ${k} then
                      let
                        refInfo = regKind.refs.${k};
                        toReg = head (filter (rName: knownRegs.${rName}.kind.kind == refInfo.refKind) knownRegNames);
                        c = refContainerOf (refInfo.type or null);
                        v = sel.a.${k};
                      in
                      if c == "list" then
                        if isList v then
                          all (checkRefTarget ruleName toReg) v
                        else
                          throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector ref list '${k}' expects a list"
                      else if c == "attrs" then
                        if isAttrs v && !(v ? id_hash) then
                          all (checkRefTarget ruleName toReg) (attrValues v)
                        else
                          throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector ref attrs '${k}' expects an attrset"
                      else if v == null then
                        true
                      else
                        checkRefTarget ruleName toReg v
                    else if regKind.options ? ${k} then
                      let
                        ft = optionFinalType (regKind.options.${k}.type or null);
                      in
                      if !isAttrs ft || (ft.check or (_: true)) sel.a.${k} then
                        true
                      else
                        throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector field '${k}' on kind '${regKind.kind}' failed option type check"
                    else
                      throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector references undeclared field '${k}' on kind '${regKind.kind}'"
                  ) (attrNames sel.a)
              else if tag == "kind" || tag == "subkind" then
                let
                  ok =
                    (sel.identity or null) == algebra.markOf regKind
                    || (tag == "subkind" && ((regKind.__kindAncestors or { }) ? ${sel.kind or ""}));
                in
                if ok then
                  true
                else
                  throw "gen-rules.typedRelationalProgram: rule '${ruleName}' selector `sel.${tag}` does not match kind '${regKind.kind}' of registry '${regName}'"
              else if tag == "entity" then
                let
                  sk = sel.kind or null;
                  skId =
                    if !isAttrs sk then
                      null
                    else if sk ? identity then
                      sk.identity
                    else if algebra.hasMark sk then
                      algebra.markOf sk
                    else
                      null;
                  id = sel.id_hash or null;
                in
                if skId != algebra.markOf regKind then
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
              else if tag == "not" then
                validateSelector ruleName regName regKind parentInfo (sel.selector or null)
              else if tag == "has" || tag == "within" then
                if parentInfo == null then
                  throw "gen-rules.typedRelationalProgram: rule '${ruleName}' `sel.${tag}` requires `parentVar` and `parentField` on the select entry"
                else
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

          # 4. Validate rules, literals, selects, and guards upfront.
          checkTypedRule =
            r:
            let
              _ = rawLitsOfRule r;
              checkLit =
                posLabel: lit:
                let
                  rk =
                    if isString lit.rel || isAttrs lit.rel then
                      relTagKey lit.rel
                    else
                      throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} relation must be a string or tagged relation";
                  sig =
                    if allSigs ? ${rk} then
                      allSigs.${rk}
                    else
                      throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} references unknown relation ${toJSON lit.rel}";
                in
                if !isList lit.args || length lit.args != length sig then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} applies ${toJSON lit.rel} to ${toString (length lit.args)} arg(s), expected arity ${toString (length sig)}"
                else
                  concatMap (
                    i:
                    let
                      a = elemAt lit.args i;
                      regName = elemAt sig i;
                    in
                    if isVar a then
                      let
                        _v = closedRecord "typedRelationalProgram rule '${r.name}' ${posLabel} var" [ "var" ] [ ] a;
                      in
                      [
                        {
                          var = _v.var;
                          inherit regName;
                        }
                      ]
                    else if isAttrs a && a ? id then
                      let
                        _id = closedRecord "typedRelationalProgram rule '${r.name}' ${posLabel} id" [ "id" ] [ ] a;
                      in
                      if byRegId.${regName} ? ${_id.id} then
                        [ ]
                      else
                        throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} entity '${_id.id}' is not registered in '${regName}'"
                    else
                      throw "gen-rules.typedRelationalProgram: rule '${r.name}' ${posLabel} literal arg must be `{ var }` or `{ id }`, got ${typeOf a}"
                  ) (genList (i: i) (length sig));

              posBindings = concatMap (checkLit "pos") r.pos;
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
                  regKind = knownRegs.${regName}.kind;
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
                        pRegKind = knownRegs.${pRegName}.kind;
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
                    k = knownRegs.${regName}.kind;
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
                      optType = k.options.${_o.field}.type or null;
                      fieldName = _o.field;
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
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard `lit` must be a scalar, got ${typeOf v}"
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
                else if (lc.kind == "entity") != (rc.kind == "entity") then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard cannot compare an entity with a scalar field/literal"
                else if elem _g.op orderGuardOps then
                  if lc.kind == "field" && !(isPureNumericType lc.optType) then
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' order operator '${_g.op}' requires a purely numeric field, got '${lc.fieldName}'"
                  else if rc.kind == "field" && !(isPureNumericType rc.optType) then
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' order operator '${_g.op}' requires a purely numeric field, got '${rc.fieldName}'"
                  else if lc.kind == "lit" && lc.val != null && !(isInt lc.val || isFloat lc.val) then
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' order operator '${_g.op}' requires a numeric literal, got ${typeOf lc.val}"
                  else if rc.kind == "lit" && rc.val != null && !(isInt rc.val || isFloat rc.val) then
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' order operator '${_g.op}' requires a numeric literal, got ${typeOf rc.val}"
                  else
                    true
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
            ++ concatMap (r: attrValues r.varRegs) checkedRules
          );

          # Disjoint id_hash across used registries.
          _crossDisjoint =
            let
              tagged = concatMap (
                r:
                map (id: {
                  inherit id;
                  reg = r;
                }) regIds.${r}
              ) usedRegs;
              grouped = groupBy (x: x.id) tagged;
              dups = filter (id: length grouped.${id} > 1) (attrNames grouped);
            in
            if dups != [ ] then
              throw "gen-rules.typedRelationalProgram: cross-kind `id_hash` collision '${head dups}' across registries ${
                toJSON (map (x: x.reg) grouped.${head dups})
              }"
            else
              true;

          # 5. Select contexts & cross-kind parentMatches evaluator (R3/C4).
          mkSelectCtx =
            rName: pf:
            let
              reg = knownRegs.${rName};
              m = byRegId.${rName};
            in
            select.adapters.registry.mkContext {
              nodes = regIds.${rName};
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
            }) knownRegNames
          );

          matchTypedSelector =
            regName: pf: pRegName: sel: id:
            let
              ctx = if pf == null then selectCtxByReg.${regName} else mkSelectCtx regName pf;
              tag = sel.__sel;
            in
            if tag == "parentMatches" then
              let
                p = byRegId.${regName}.${id}.${pf} or null;
              in
              if p == null then false else select.matches sel.selector p.id_hash selectCtxByReg.${pRegName}
            else if tag == "not" && pf != null && pRegName != regName then
              !(matchTypedSelector regName pf pRegName sel.selector id)
            else if tag == "and" && pf != null && pRegName != regName then
              all (sub: matchTypedSelector regName pf pRegName sub id) sel.selectors
            else if tag == "any" && pf != null && pRegName != regName then
              any (sub: matchTypedSelector regName pf pRegName sub id) sel.selectors
            else
              select.matches sel id ctx;

          # 6. Materialize input relations (`kind`, `ref`, `rev`).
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
                raw =
                  if hasAttr s.field fromMap.${srcId} then
                    fromMap.${srcId}.${s.field}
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

          inputFacts = map (s: {
            relation = s.rel;
            signature = s.sig;
            tuples =
              if s.rel.tag == "kind" then
                map (id: [ id ]) regIds.${s.fromReg}
              else if s.rel.tag == "ref" then
                extractRefPairs s
              else
                map (p: [
                  (elemAt p 1)
                  (elemAt p 0)
                ]) (extractRefPairs s);
          }) inputSpecs;

          # Table of all known input/fact/prior-fact/prior-derived tuples for R4 join (including undefined facts).
          priorDerivedTuples =
            if prior == null then
              { }
            else
              let
                byRel = groupBy (xs: head xs) (map builtins.fromJSON prior.program.atoms);
              in
              builtins.mapAttrs (_: xss: map builtins.tail xss) byRel;

          joinTablesByKey =
            (if priorIsTyped then prior._typedMeta.joinTables else { })
            // priorDerivedTuples
            // listToAttrs (
              map (f: {
                name = relTagKey f.relation;
                value = f.tuples;
              }) inputFacts
            )
            // listToAttrs (
              map (f: {
                name = relTagKey f.relation;
                value = f.tuples ++ f.undefined;
              }) normalizedFacts
            );

          # 7. Lower selects & guards (with R4 multi-literal hash-join and R1 read-field tracking).
          collectSelectorAttrs =
            sel:
            let
              tag = sel.__sel;
            in
            if tag == "attrs" then
              filter (k: k != "name") (attrNames sel.a)
            else if tag == "and" || tag == "any" then
              concatMap collectSelectorAttrs sel.selectors
            else if tag == "not" || tag == "has" || tag == "within" then
              collectSelectorAttrs sel.selector
            else
              [ ];

          lowerRuleFilters =
            r:
            let
              sels = r.selects or [ ];
              guards = r.guards or [ ];
              selLowered = genList (
                i:
                let
                  s = elemAt sels i;
                  regName = r.varRegs.${s.var};
                  pf = s.parentField or null;
                  pRegName = if s ? parentVar then r.varRegs.${s.parentVar} else regName;
                  rel = {
                    tag = "selectFilter";
                    pass = passIndex;
                    rule = r.name;
                    index = i;
                  };
                  matchedIds = filter (id: matchTypedSelector regName pf pRegName s.selector id) regIds.${regName};
                  attrFields = collectSelectorAttrs s.selector;
                  readRecs = concatMap (
                    id:
                    map (f: {
                      reg = regName;
                      inherit id;
                      field = f;
                      value = byRegId.${regName}.${id}.${f};
                    }) attrFields
                  ) regIds.${regName};
                  whenRec =
                    if hasWhen s.selector then
                      [
                        {
                          inherit
                            regName
                            pf
                            pRegName
                            ;
                          inherit (s) selector;
                          expectedIds = matchedIds;
                        }
                      ]
                    else
                      [ ];
                in
                {
                  fact = {
                    relation = rel;
                    signature = [ regName ];
                    tuples = map (id: [ id ]) matchedIds;
                  };
                  lit = {
                    inherit rel;
                    args = [ { var = s.var; } ];
                  };
                  inherit readRecs whenRec;
                }
              ) (length sels);

              # R4: hash-join positive input literals sharing variables with `vars`.
              envsForVars =
                vars:
                let
                  varSet = prelude.genAttrs vars (_: true);
                  inputPosLits = filter (l: joinTablesByKey ? ${relTagKey l.rel}) r.pos;
                  litVars = l: map (a: a.var) (filter isVar l.args);
                  joinLit =
                    envs: lit:
                    let
                      tuples = joinTablesByKey.${relTagKey lit.rel};
                      args = lit.args;
                      arity = length args;
                      sampleEnv = head envs;
                      sharedIdxs = filter (
                        i:
                        let
                          a = elemAt args i;
                        in
                        isVar a && (sampleEnv ? ${a.var})
                      ) (genList (i: i) arity);
                      constIdxs = filter (i: !(isVar (elemAt args i))) (genList (i: i) arity);
                      keyOf = vals: toJSON vals;
                      filteredTuples = filter (t: all (i: elemAt t i == (elemAt args i).id) constIdxs) tuples;
                      groupedTuples = groupBy (t: keyOf (map (i: elemAt t i) sharedIdxs)) filteredTuples;
                      bindRemaining =
                        baseEnv: t:
                        foldl' (
                          acc: i:
                          if acc == null then
                            null
                          else
                            let
                              a = elemAt args i;
                              val = elemAt t i;
                            in
                            if !(isVar a) then
                              acc
                            else if acc ? ${a.var} then
                              if acc.${a.var} == val then acc else null
                            else
                              acc // { ${a.var} = val; }
                        ) baseEnv (genList (i: i) arity);
                    in
                    concatMap (
                      env:
                      let
                        k = keyOf (map (i: env.${(elemAt args i).var}) sharedIdxs);
                      in
                      concatMap (
                        t:
                        let
                          e = bindRemaining env t;
                        in
                        if e == null then [ ] else [ e ]
                      ) (groupedTuples.${k} or [ ])
                    ) envs;
                  # Greedily join connected input literals covering `vars`.
                  stepJoin =
                    state:
                    if state.remaining == [ ] then
                      state.envs
                    else
                      let
                        boundSet = if state.envs == [ ] then { } else head state.envs;
                        connected = filter (l: any (v: boundSet ? ${v}) (litVars l)) state.remaining;
                        picked =
                          if connected != [ ] then
                            head connected
                          else
                            let
                              withTarget = filter (l: any (v: varSet ? ${v}) (litVars l)) state.remaining;
                            in
                            if withTarget != [ ] then head withTarget else null;
                      in
                      if picked == null then
                        state.envs
                      else
                        stepJoin {
                          envs = joinLit state.envs picked;
                          remaining = filter (l: l != picked) state.remaining;
                        };
                  joined = stepJoin {
                    envs = [ { } ];
                    remaining = inputPosLits;
                  };
                  boundAfter = if joined == [ ] then { } else head joined;
                  missingVars = filter (v: !(boundAfter ? ${v})) vars;
                  completed = foldl' (
                    envs: v: concatMap (env: map (id: env // { ${v} = id; }) regIds.${r.varRegs.${v}}) envs
                  ) joined missingVars;
                in
                prelude.unique (map (env: builtins.intersectAttrs varSet env) completed);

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

              fieldOperands =
                g:
                (if isAttrs g.left && g.left ? var && g.left ? field then [ g.left ] else [ ])
                ++ (if isAttrs g.right && g.right ? var && g.right ? field then [ g.right ] else [ ]);

              guardLowered = genList (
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
                  envs = envsForVars vars;
                  passingEnvs = filter (
                    env: evalGuardOp g.op (evalOperand env g.left) (evalOperand env g.right)
                  ) envs;
                  fOps = fieldOperands g;
                  readRecs = concatMap (
                    env:
                    map (opnd: {
                      reg = r.varRegs.${opnd.var};
                      id = env.${opnd.var};
                      field = opnd.field;
                      value = byRegId.${r.varRegs.${opnd.var}}.${env.${opnd.var}}.${opnd.field};
                    }) fOps
                  ) envs;
                in
                {
                  fact = {
                    relation = rel;
                    signature = sig;
                    tuples = map (env: map (v: env.${v}) vars) passingEnvs;
                  };
                  lit = {
                    inherit rel;
                    args = map (v: { var = v; }) vars;
                  };
                  inherit readRecs;
                }
              ) (length guards);
            in
            {
              facts = map (x: x.fact) (selLowered ++ guardLowered);
              rule = {
                inherit (r) name head;
                pos = r.pos ++ map (x: x.lit) (selLowered ++ guardLowered);
                neg = r.neg or [ ];
              };
              readRecs = concatMap (x: x.readRecs) (selLowered ++ guardLowered);
              whenRecs = concatMap (x: x.whenRec) selLowered;
            };

          lowered = map lowerRuleFilters checkedRules;

          # 8. R1: Verify prior's world is unchanged (ids, input tuples, read option values, and `when` tables).
          _checkPriorWorld =
            if !priorIsTyped then
              true
            else
              let
                pm = prior._typedMeta;
                _idsOk = all (
                  rName:
                  let
                    expectedIds = pm.regIdsByName.${rName};
                    actualIds = regIds.${rName};
                  in
                  if expectedIds == actualIds then
                    true
                  else
                    throw "gen-rules.typedRelationalProgram: registry '${rName}' entities changed since `prior` (expected ${toJSON expectedIds}, got ${toJSON actualIds})"
                ) (attrNames pm.regIdsByName);
                _inputsOk = all (
                  f:
                  let
                    rk = relTagKey f.relation;
                  in
                  if !(pm.inputTuples ? ${rk}) || pm.inputTuples.${rk} == f.tuples then
                    true
                  else
                    throw "gen-rules.typedRelationalProgram: registry/reference ${toJSON f.relation} changed since `prior`"
                ) inputFacts;
                _fieldsOk = all (
                  rd:
                  let
                    actualVal = byRegId.${rd.reg}.${rd.id}.${rd.field};
                  in
                  if actualVal == rd.value then
                    true
                  else
                    throw "gen-rules.typedRelationalProgram: field '${rd.field}' on entity '${rd.id}' in registry '${rd.reg}' changed since `prior`"
                ) pm.readFields;
                _whenOk = all (
                  w:
                  let
                    actualIds = filter (
                      id: matchTypedSelector w.regName w.pf w.pRegName w.selector id
                    ) regIds.${w.regName};
                  in
                  if actualIds == w.expectedIds then
                    true
                  else
                    throw "gen-rules.typedRelationalProgram: `when` selector result on registry '${w.regName}' changed since `prior`"
                ) pm.whenChecks;
              in
              _idsOk && _inputsOk && _fieldsOk && _whenOk;

          priorInputTuples = if priorIsTyped then prior._typedMeta.inputTuples else { };
          allCurrentFacts = builtins.seq (_checkUniqueMarks && _crossDisjoint && _checkPriorWorld) (
            normalizedFacts
            ++ filter (f: !(priorInputTuples ? ${relTagKey f.relation})) (
              map (f: {
                inherit (f) relation signature tuples;
              }) inputFacts
            )
            ++ concatMap (x: x.facts) lowered
          );

          domains = builtins.seq (length (attrNames relSigByKey)) (
            (if prior != null then prior.domains else { })
            // listToAttrs (
              map (rName: {
                name = rName;
                value = regIds.${rName};
              }) usedRegs
            )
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

          # 9. Aggregate: validate tuple tagged rels & registry-scoped group names (delegating rest to gen-program).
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
                _tuplesOk =
                  if isList _aggRec.tuples then
                    all (
                      t:
                      if isAttrs t && t ? rel then
                        let
                          _ = checkTaggedRelShape "typedRelationalProgram aggregate tuple" t.rel;
                        in
                        true
                      else
                        true
                    ) _aggRec.tuples
                  else
                    throw "gen-rules.typedRelationalProgram: `aggregate.tuples` must be a list";
                tupleGroups = prelude.genAttrs (map (t: t.group) (builtins.seq _tuplesOk _aggRec.tuples)) (_: true);
                _checkGroupIds = all (
                  g:
                  if isString g && (allDisplayKeys ? ${g}) && !(allKnownIds ? ${g}) then
                    throw "gen-rules.typedRelationalProgram: aggregate group '${g}' is a registry display name, not a typed entity `id_hash`"
                  else if !isString g || g == "" || (!(allKnownIds ? ${g}) && !(tupleGroups ? ${g})) then
                    throw "gen-rules.typedRelationalProgram: aggregate group '${toString g}' has no tuples and is not a registered entity"
                  else
                    true
                ) _aggRec.groups;
              in
              builtins.seq _checkGroupIds (
                program.aggregate (
                  aggSpec
                  // {
                    source = solved;
                  }
                )
              );

          checkedAtom =
            rel: ids:
            let
              _ = if isAttrs rel then checkTaggedRelShape "typedRelationalProgram.atom" rel else true;
            in
            if !isList ids then
              throw "gen-rules.typedRelationalProgram.atom: arguments for relation ${toJSON rel} must be a list, got ${typeOf ids}"
            else
              builtins.seq _ (solved.atom rel ids);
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
            inherit passIndex allSigs;
            registries = knownRegs;
            regIdsByName =
              (if priorIsTyped then prior._typedMeta.regIdsByName else { })
              // listToAttrs (
                map (rName: {
                  name = rName;
                  value = regIds.${rName};
                }) (attrNames registries)
              );
            inputTuples =
              priorInputTuples
              // listToAttrs (
                map (f: {
                  name = relTagKey f.relation;
                  value = f.tuples;
                }) inputFacts
              );
            joinTables = joinTablesByKey;
            readFields =
              (if priorIsTyped then prior._typedMeta.readFields else [ ]) ++ concatMap (x: x.readRecs) lowered;
            whenChecks =
              (if priorIsTyped then prior._typedMeta.whenChecks else [ ]) ++ concatMap (x: x.whenRecs) lowered;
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
