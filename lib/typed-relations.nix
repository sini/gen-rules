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
    isList
    isString
    length
    listToAttrs
    toJSON
    ;

  isVar = a: isAttrs a && a ? var;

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

  # Comparison with `null`: `null` represents an absent optional field and is neither equal nor
  # unequal to any value; every guard operator (`=`, `!=`, `<`, `<=`, `>`, `>=`) evaluates to `false`
  # when either operand is `null`.
  evalGuardOp =
    op: lv: rv:
    if lv == null || rv == null then
      false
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
          "interpretation"
          "extraDeclarations"
          "aggregate"
        ];
        open = true;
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
          interpretation = args.interpretation or [ ];
          extraDeclarations = args.extraDeclarations or [ ];
          aggSpec = args.aggregate or null;

          _checkRegs =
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
                  reg = registries.${rName};
                in
                if !isAttrs reg || !(reg ? kind) || !(reg ? entries) || !isAttrs reg.entries then
                  throw "gen-rules.typedRelationalProgram: registry '${rName}' must have `kind` and attrset `entries`"
                else
                  builtins.seq (requireSchemaKind "typedRelationalProgram" reg.kind) true
              ) (attrNames registries);

          regByMark = listToAttrs (
            map (rName: {
              name = algebra.markOf registries.${rName}.kind;
              value = rName;
            }) (builtins.seq _checkRegs (attrNames registries))
          );

          # Index registries lazily per registry name (only forced for registries touched by rules).
          byRegId = builtins.mapAttrs indexKindRegistry registries;
          regIds = builtins.mapAttrs (_: m: attrNames m) byRegId;

          # Collect all tagged input relations (`kindRelation`, `refRelation`, `revRelation`) used in `rules`.
          litsOfRule =
            r:
            (
              if isAttrs r && r ? head && r ? pos then
                [ r.head ] ++ r.pos ++ (r.neg or [ ])
              else
                throw "gen-rules.typedRelationalProgram: each rule must have `name`, `head`, `pos`"
            );

          allLits = concatMap litsOfRule rules;

          inputRelEntries =
            let
              taggedLits = filter (l: isAttrs (l.rel or null)) allLits;
              keyed = map (l: {
                key = relTagKey l.rel;
                rel = l.rel;
              }) taggedLits;
              grouped = groupBy (x: x.key) keyed;
            in
            map (k: (head grouped.${k}).rel) (attrNames grouped);

          # Map each tagged input relation to its signature (registry names) & validate against schemas.
          inputRelSpec =
            rel:
            let
              tag = rel.tag or null;
              mark = rel.mark or null;
              fromReg =
                if mark != null && (regByMark ? ${mark}) then
                  regByMark.${mark}
                else
                  throw "gen-rules.typedRelationalProgram: relation ${toJSON rel} does not match any declared registry kind";
            in
            if tag == "kind" then
              {
                inherit rel fromReg;
                sig = [ fromReg ];
              }
            else if tag == "ref" || tag == "rev" then
              let
                field = rel.field or "";
                fromKind = registries.${fromReg}.kind;
                refInfo =
                  if fromKind.refs ? ${field} then
                    fromKind.refs.${field}
                  else
                    throw "gen-rules.typedRelationalProgram: kind '${fromKind.kind}' has no reference field '${field}'";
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
              }
            else
              throw "gen-rules.typedRelationalProgram: unknown tagged relation ${toJSON rel}";

          inputSpecs = map inputRelSpec inputRelEntries;
          inputSigByKey = listToAttrs (
            map (s: {
              name = relTagKey s.rel;
              value = s.sig;
            }) inputSpecs
          );

          priorDerivedRels =
            if prior == null then
              { }
            else if isAttrs prior && prior ? _typedMeta then
              prior._typedMeta.derivedRels
            else
              throw "gen-rules.typedRelationalProgram: `prior` must be `null` or a previous `typedRelationalProgram` result";

          allSigs =
            builtins.mapAttrs (_: sig: sig) priorDerivedRels
            // inputSigByKey
            // listToAttrs (
              map (name: {
                name = relTagKey name;
                value = relations.${name};
              }) (attrNames relations)
            );

          # Static rule validation: refuse input-relation heads, unbound vars in head/neg/selects/guards,
          # and undeclared guard option fields.
          checkTypedRule =
            r:
            let
              _headNotInput =
                if isAttrs (r.head.rel or null) then
                  throw "gen-rules.typedRelationalProgram: rule '${r.name}' cannot have input relation ${toJSON r.head.rel} as its head"
                else
                  true;
              checkLit =
                posLabel: lit:
                let
                  rk = relTagKey lit.rel;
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
                        a = elemAt lit.args i;
                        regName = elemAt sig i;
                      in
                      if isVar a then
                        [
                          {
                            var = a.var;
                            inherit regName;
                          }
                        ]
                      else
                        [ ]
                    ) (genList (i: i) (length sig));
              posBindings = builtins.seq _headNotInput (concatMap (checkLit "pos") r.pos);
              headBindings = checkLit "head" r.head;
              negBindings = concatMap (checkLit "neg") (r.neg or [ ]);
              posVarSet = prelude.genAttrs (map (b: b.var) posBindings) (_: true);

              unsafeSel = filter (s: !(posVarSet ? ${s.var})) (r.selects or [ ]);
              unsafeGuard = filter (
                g:
                (isVar g.left && !(posVarSet ? ${g.left.var})) || (isVar g.right && !(posVarSet ? ${g.right.var}))
              ) (r.guards or [ ]);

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

              checkGuardField =
                opnd:
                if isAttrs opnd && opnd ? var && opnd ? field then
                  let
                    regName = varRegs.${opnd.var};
                    k = registries.${regName}.kind;
                  in
                  if k.options ? ${opnd.field} then
                    true
                  else
                    throw "gen-rules.typedRelationalProgram: rule '${r.name}' guard references undeclared field '${opnd.field}' on kind '${k.kind}'"
                else
                  true;
              _guardsOk = all (g: checkGuardField g.left && checkGuardField g.right) (r.guards or [ ]);
            in
            if unsafeSel != [ ] then
              throw "gen-rules.typedRelationalProgram: rule '${r.name}' has unbound select variable(s) ${
                toJSON (map (s: s.var) unsafeSel)
              }"
            else if unsafeGuard != [ ] then
              throw "gen-rules.typedRelationalProgram: rule '${r.name}' has unbound guard variable(s)"
            else
              builtins.seq _guardsOk (r // { inherit varRegs; });

          checkedRules = map checkTypedRule rules;

          usedRegs = prelude.unique (
            concatMap (s: s.sig) inputSpecs ++ concatMap (name: relations.${name}) (attrNames relations)
          );
          _crossDisjoint = checkCrossKindDisjoint usedRegs byRegId;

          # Build gen-select contexts lazily per used registry.
          selectCtxByReg = listToAttrs (
            map (
              rName:
              let
                reg = registries.${rName};
                m = byRegId.${rName};
                ids = regIds.${rName};
                pf = reg.parentField or null;
              in
              {
                name = rName;
                value = select.adapters.registry.mkContext {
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
              }
            ) usedRegs
          );

          extractRefPairs =
            s:
            let
              fromMap = byRegId.${s.fromReg};
              toMap = byRegId.${s.toReg};
              multi = (s.refInfo.multi or false) || (s.refInfo.list or false);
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
              else if multi then
                if isList raw then
                  map (checkOne srcId) raw
                else
                  throw "gen-rules.typedRelationalProgram: multi ref '${s.fromReg}.${s.field}' on '${srcId}' expected a list, got ${builtins.typeOf raw}"
              else
                [ (checkOne srcId raw) ]
            ) regIds.${s.fromReg};

          # Materialize input relations + compiled selector/guard tables as plain facts for gen-program.
          inputFacts = map (
            s:
            if s.rel.tag == "kind" then
              {
                relation = s.rel;
                inherit (s) sig;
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

          inputFactsByKey = listToAttrs (
            map (f: {
              name = relTagKey f.relation;
              value = f;
            }) inputFacts
          );

          # Lower `selects` and `guards` on each rule into finite plain-data fact relations.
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
                  ctx = selectCtxByReg.${regName};
                  rel = {
                    tag = "selectFilter";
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

          # Prior facts + lowered filter facts + input facts (skipping any prior-frozen input facts).
          priorFactKeys = if prior == null then { } else prior._typedMeta.factKeys;
          allCurrentFacts = builtins.seq _crossDisjoint (
            filter (f: !(priorFactKeys ? ${relTagKey f.relation})) (
              map (f: {
                inherit (f) relation signature tuples;
              }) inputFacts
              ++ concatMap (x: x.facts) lowered
            )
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
            prior = if prior == null then null else prior.solved;
            facts = allCurrentFacts;
            rules = map (x: x.rule) lowered;
          };

          aggResult =
            if aggSpec == null then
              null
            else
              let
                _aggAttr =
                  if isAttrs aggSpec && isList (aggSpec.groups or null) && isList (aggSpec.tuples or null) then
                    true
                  else
                    throw "gen-rules.typedRelationalProgram: `aggregate` must be `{ groups; tuples; comparison ? null; }`";
                allDisplayKeys = prelude.genAttrs (concatMap (rName: attrNames registries.${rName}.entries) (
                  attrNames registries
                )) (_: true);
                allKnownIds = prelude.genAttrs (concatMap (rName: regIds.${rName}) usedRegs) (_: true);
                _checkGroupIds = all (
                  g:
                  if isString g && (allDisplayKeys ? ${g}) && !(allKnownIds ? ${g}) then
                    throw "gen-rules.typedRelationalProgram: aggregate group '${g}' is a registry display name, not a typed entity `id_hash`"
                  else
                    true
                ) (builtins.seq _aggAttr aggSpec.groups);
              in
              builtins.seq _checkGroupIds (
                program.aggregate (
                  aggSpec
                  // {
                    source = solved;
                  }
                )
              );
        in
        builtins.seq _checkRegs {
          inherit (solved)
            program
            model
            declarations
            declaredCandidates
            atom
            ;
          aggregate = aggResult;
          solved = solved;
          _typedMeta = {
            derivedRels = priorDerivedRels // relations;
            factKeys =
              priorFactKeys
              // listToAttrs (
                map (f: {
                  name = relTagKey f.relation;
                  value = true;
                }) allCurrentFacts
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
