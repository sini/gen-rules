# The door: Reynolds 1972 §6's one `apply` function, interpreting the records `defunctionalize` wrote.
# The ONLY place in gen a closure is applied (design Q8 (c′)). Its call is the unifying spec's (§2.8):
#   { id; context; sources; captured ? null; args ? null; } -> Either { output; scope; }
# (`args` is a terminal's: the call that applies a declared terminal slot, `terminalSlots` below)
# and every refusal is a value (`{ left = { code; witness; }; }`), never a throw (ADR-0025 item 1).
{
  T,
  aspects,
  prelude,
  program,
  walk,
}:
let
  W = walk;
  tm = T.term;
  inherit (builtins)
    all
    attrNames
    concatMap
    filter
    fromJSON
    head
    intersectAttrs
    isAttrs
    isList
    listToAttrs
    match
    ;
  ok = v: { right = v; };
  # THE DECLARED TERMINAL SLOTS of a rule contract, normalised and validated: `{ right = [ { ctor; at; } ]; }`
  # deduplicated (an exact duplicate is idempotent) and sorted, or a refusal naming the slot.
  terminalSlots =
    contract:
    let
      ts = contract.terminals or [ ];
      valid =
        s:
        isAttrs s
        &&
          attrNames s == [
            "at"
            "ctor"
          ]
        && builtins.isString s.ctor
        && builtins.elem s.ctor program.ctorNames
        && isList s.at
        && s.at != [ ]
        && all (g: builtins.isString g && g != "") s.at;
      uniq = builtins.foldl' (acc: s: if builtins.elem s acc then acc else acc ++ [ s ]) [ ] ts;
      sorted = builtins.sort (a: b: builtins.toJSON a < builtins.toJSON b) uniq;
      n = builtins.length sorted;
      isPrefix =
        a: b:
        builtins.length a < builtins.length b
        && builtins.genList (i: builtins.elemAt b i) (builtins.length a) == a;
      overlaps = concatMap (
        i:
        concatMap (
          j:
          let
            a = builtins.elemAt sorted i;
            b = builtins.elemAt sorted j;
          in
          if i < j && a.ctor == b.ctor && (isPrefix a.at b.at || isPrefix b.at a.at) then
            [
              [
                a
                b
              ]
            ]
          else
            [ ]
        ) (builtins.genList (x: x) n)
      ) (builtins.genList (x: x) n);
    in
    if !isList ts then
      refuse "terminal-slots-malformed" {
        message = "a contract's `terminals` is a list of `{ ctor; at; }`; this one is a ${builtins.typeOf ts}";
      }
    else if filter (s: !(valid s)) ts != [ ] then
      refuse "terminal-slot-malformed" {
        message = "a declared terminal slot is `{ ctor; at; }`: ctor one of ${builtins.toJSON program.ctorNames}, at a non-empty list of non-empty names";
      }
    else if overlaps != [ ] then
      refuse "terminal-slots-overlap" {
        slots = head overlaps;
        message = "two declared terminal slots of `${(head (head overlaps)).ctor}` overlap by prefix (${
          builtins.toJSON (map (x: x.at) (head overlaps))
        }); one would replace the other's enclosing value";
      }
    else
      ok sorted;
  slotsOf = contract: (terminalSlots contract).right or [ ];
  shortId = id: if builtins.stringLength id > 120 then builtins.substring 0 120 id + "…" else id;
  refuse = code: witness: { left = { inherit code witness; }; };
  # THE IDENTIFY STEP IS TOTAL. An id is decoded only once it matches refId's whole grammar, because
  # `fromJSON` aborts uncatchably on malformed input on all three evaluators, and a prefix match
  # (`{"declared":…`) lets a truncated or ill-shaped record through to the decode. The grammar is
  # unit 1's encoding (`toJSON` of a one-key `declared`/`nested` record, keys sorted), written as
  # gen-aspects writes it for the same decode. The length is bounded before any match: `match`
  # overflows the C++ stack on a long subject (64002 characters on nix and Determinate), so the bound
  # is a quarter of the measured ceiling, nesting depth 7 at refId's growth (den v1's maximum is 3).
  maxIdLength = 8192;
  jstr = "\"([^\\\\\"]|\\\\([\"\\\\/bfnrt]|u[0-9a-fA-F]{4}))*\"";
  jseg = "(${jstr}|-?[0-9]+)";
  jstrs = "(${jstr}(,${jstr})*)?";
  jreads = "(null|\\[${jstrs}])";
  rxDeclared = "[{]\"declared\":[{]\"reads\":${jreads},\"site\":${jstr}[}][}]";
  # a declared site, `siteOf`'s encoding: the module key's JSON text, of any kind, then the position. The
  # cut is unique: a position is a flat list that runs to the end of the site.
  rxSite = "\\[(.*),(\\[(${jseg}(,${jseg})*)?])]";
  rxNested = "[{]\"nested\":[{]\"outer\":${jstr},\"position\":\\[(${jseg}(,${jseg})*)?],\"reads\":${jreads},\"sources\":[{](${jstr}:${jstr}(,${jstr}:${jstr})*)?[}][}][}]";
  decode =
    id:
    if
      builtins.isString id
      && builtins.stringLength id <= maxIdLength
      && (match rxDeclared id != null || match rxNested id != null)
    then
      fromJSON id
    else
      null;
  # The registration a (possibly nested) identifier descends from: `null` when any `outer` on the
  # chain is not itself refId's encoding.
  rootOf =
    d:
    if d == null then
      null
    else if d ? declared then
      d
    else
      rootOf (decode d.nested.outer);
  # Every source recorded along the chain, name by name: a level that received nothing records none, and what
  # stands in it was still written under the names of the levels above.
  recorded = d: if d ? nested then recorded (decode d.nested.outer) // d.nested.sources else { };
  # The names of `chain` that `sources` supplies from elsewhere.
  foreign = chain: sources: filter (n: (sources.${n} or null) != chain.${n}) (attrNames chain);
  genAttrs =
    ns: f:
    listToAttrs (
      map (n: {
        name = n;
        value = f n;
      }) ns
    );

  mkApply =
    {
      lambdas,
      cnf,
      declared ? null,
      nodeKinds ? null,
      plan ? null,
    }:
    let
      # The root's records under a declared identifier, from the tables a prefix of its site names, so no
      # other aspect's table is opened; a record held under the identifier itself unites with them.
      rootRecords =
        id: siteKeys:
        (if lambdas ? ${id} then [ lambdas.${id} ] else [ ])
        ++ concatMap (
          k: if lambdas ? ${k} && lambdas.${k} ? ${id} then [ lambdas.${k}.${id} ] else [ ]
        ) siteKeys;
      # a declared site's module key, as its JSON text, and its position; no position where it is not `siteOf`'s encoding
      sitePartsOf =
        d:
        let
          m = match rxSite d.declared.site;
        in
        if m != null then
          [
            (head m)
            (fromJSON (builtins.elemAt m 1))
          ]
        else
          [
            ""
            [ ]
          ];
      # the record of a rule with a published header, held under its site (`walk.ruleKey`), if the header is the one
      # that `id` says
      publishedRecords =
        id: d:
        let
          site = sitePartsOf d;
        in
        filter (r: r.id == id) (
          rootRecords (W.ruleKey d.declared.site) (
            W.siteKeys (head site) (W.prefixKeys (builtins.elemAt site 1))
          )
        );
      # THE PLANNED DOMAIN: `plan = { body; at = [ { context; sources; } ]; }`, the value the framework fires.
      # Root ids from the admitted body's door clauses; one memo per root, keyed by the root's RECEIVED source
      # projection. A row whose key cannot be formed (a throw, or outside refId's domain) is unplanned, so an
      # unrelated row never decides another row's answer. The memo lives in this door's closure only.
      openCovNames =
        if declared == null then
          nodeKinds
        else if nodeKinds == null then
          declared
        else
          filter (n: builtins.elem n nodeKinds) declared;
      recvMasks =
        rid:
        let
          p0 = W.patternOf planRegs.${rid}.fn;
          mkMask = ns: if ns == null then null else genAttrs ns (_: null);
        in
        if p0.kind == "formals" then
          let
            m = mkMask (attrNames p0.formals);
          in
          {
            keyMask = m;
            covMask = m;
          }
        else if p0.kind == "open" then
          let
            km = mkMask declared;
          in
          {
            keyMask = km;
            covMask = if openCovNames == declared then km else mkMask openCovNames;
          }
        else
          {
            keyMask = { };
            covMask = { };
          };
      memoKey =
        keyMask: covMask: ctx: srcs:
        let
          ctx0 = if covMask == null then ctx else intersectAttrs covMask ctx;
        in
        if all (n: srcs ? ${n}) (attrNames ctx0) then
          let
            s0 = if keyMask == null then srcs else intersectAttrs keyMask srcs;
            chk = T.refId {
              nested = {
                outer = "k";
                sources = s0;
                position = [ ];
                reads = null;
              };
            };
          in
          if chk ? left then null else builtins.toJSON s0
        else
          null;
      # the root's record of each closure the plan's body names, `null` where it holds none
      planRegs =
        genAttrs
          (map (c: c.body.id) (
            filter (c: isAttrs c && c ? body && (c.body.__bodyTerm or null) == "Ref") plan.body.clauses
          ))
          (
            rid:
            let
              d = decode rid;
              site = sitePartsOf d;
              rs = rootRecords rid (
                if d ? declared then W.siteKeys (head site) (W.prefixKeys (builtins.elemAt site 1)) else [ ]
              );
            in
            if rs != [ ] then
              head rs
            else
              head ((if d ? declared then publishedRecords rid d else [ ]) ++ [ null ])
          );
      planIds =
        if plan == null then
          [ ]
        else
          filter (
            rid:
            planRegs.${rid} != null
            && isAttrs planRegs.${rid}.codomain
            && slotsOf planRegs.${rid}.codomain != [ ]
          ) (attrNames planRegs);
      # a node: the public result of one call, plus its private sidecar of nested nodes
      node =
        slots: call:
        let
          res = compute call;
        in
        {
          inherit res slots;
          side =
            if res ? right then
              builtins.mapAttrs (
                k: f:
                node slots (
                  call
                  // {
                    id = k;
                    captured = f;
                  }
                )
              ) res.right.scope
            else
              { };
        };
      memo = listToAttrs (
        map (rid: {
          name = rid;
          value =
            let
              masks = recvMasks rid;
              rslots = slotsOf planRegs.${rid}.codomain;
            in
            {
              inherit (masks) keyMask covMask;
              rows = listToAttrs (
                concatMap (
                  row:
                  let
                    k = builtins.tryEval (memoKey masks.keyMask masks.covMask row.context row.sources);
                  in
                  if k.success && k.value != null then
                    [
                      {
                        name = k.value;
                        value = node rslots {
                          id = rid;
                          inherit (row) context sources;
                        };
                      }
                    ]
                  else
                    [ ]
                ) plan.at
              );
            };
        }) planIds
      );
      memoNode =
        rid: ctx: srcs:
        let
          m = memo.${rid};
          k = memoKey m.keyMask m.covMask ctx srcs;
        in
        if k != null && m.rows ? ${k} then m.rows.${k} else null;
      # the node of an id's parent: a planned root, or a planned node's sidecar entry; null when unplanned
      nodeOf =
        call: dd:
        let
          o = dd.nested.outer;
          od = decode o;
        in
        if memo ? ${o} then
          memoNode o call.context call.sources
        else if od != null && od ? nested then
          let
            pp = nodeOf call od;
          in
          if pp != null then pp.side.${o} or null else null
        else
          null;
      # What the closure receives (moved here from gen-aspects' context door). A formals
      # pattern is narrowed to its formals; an open pattern gets D, narrowed to E where E is declared
      # (unifying §2.8, UP3); `{ }:` gets `{ }`.
      received =
        p: context:
        if p.kind == "formals" then
          let
            missing = filter (n: !(context ? ${n})) p.required;
          in
          if missing != [ ] then
            refuse "required-coordinate-absent" {
              inherit missing;
              message = "the closure requires coordinate(s) ${builtins.toJSON missing} that the context does not carry; its door node's condition `has` should have kept it from firing";
            }
          else
            ok (intersectAttrs p.formals context)
        else if p.kind == "open" then
          let
            d = if declared == null then context else intersectAttrs (genAttrs declared (_: null)) context;
          in
          ok (if nodeKinds == null then d else intersectAttrs (genAttrs nodeKinds (_: null)) d)
        else
          ok { };

      # The guard codomain: aspect content (an attrset, or a module function of `cnf.moduleArgs`),
      # lowered with the same walk, every closure at an aspect position a nested door node. A module
      # function, the whole output or nested, passes through `mode.moduleFn`: its result is checked
      # when the module system applies it, and a closure in it is refused by name.
      lowerGuard =
        mode: v:
        if (isAttrs v && !(v ? __functor)) || (W.isCallable v && aspects.mkIsModuleFn cnf v) then
          let
            w = (W.walk mode).guardResultAt [ ] v;
          in
          if w.bad != [ ] then
            refuse "guard-codomain" {
              position = (head w.bad).pos;
              message = "the closure's output holds ${(head w.bad).why} at ${builtins.toJSON (head w.bad).pos}";
            }
          else
            ok w
        else
          refuse "guard-codomain" {
            position = [ ];
            message = "a closure at an aspect position returns aspect content: an attrset, or a module function of `cnf.moduleArgs`; this one returned a ${builtins.typeOf v}";
          };

      # The rule codomain: fired declarations of gen-program's rows, each inside the declared contract,
      # and closures (nested door rules). The check is gen-program's own (`codomainBreaches`), so the
      # row table has one home. A `null` `binds`/`suppresses` is the over-approximation, and the check
      # itself reads it as admitting every name of its field: a door rule declaring it FIRES, so `null`
      # is an admission at the firing, never a refusal (the over-approximation refusal belongs to a head
      # analysis, deferred) and never an abort.
      lowerRule =
        contract: mode: v:
        if !isList v then
          refuse "rule-codomain" {
            message = "a rule closure returns a list of declarations; this one returned a ${builtins.typeOf v}";
          }
        else if terminalSlots contract ? left then
          (terminalSlots contract)
        else
          let
            ws = builtins.genList (
              i:
              let
                x = builtins.elemAt v i;
              in
              if !(W.isRule x) then
                lowerSlots i x
              else if x ? __functor then
                (W.walk (mode // { ruleKey = null; })).aspectAt [ i ] x
              else
                (W.walk mode).aspectAt [ i ] x
            ) (builtins.length v);
            # Declared terminal slots `{ ctor; at; }`: deduplicated and order-normalised, so a repeated or
            # reordered declaration lowers identically. Presence is decided level by level where the
            # declaration is read; the slot value and every intermediate stay unforced at the firing.
            slots = slotsOf contract;
            setAt =
              p: nv: x:
              if p == [ ] then
                nv
              else if isAttrs x && x ? ${head p} then
                x // { ${head p} = setAt (builtins.tail p) nv x.${head p}; }
              else
                x;
            getAt = p: x: if p == [ ] then x else getAt (builtins.tail p) x.${head p};
            lowerSlots =
              i: x:
              builtins.foldl' (
                w: s:
                let
                  pos = [ i ] ++ s.at;
                  id' = mode.idOf pos { reads = null; };
                in
                {
                  value = setAt s.at (tm.ref id') w.value;
                  found = w.found ++ [
                    {
                      inherit pos;
                      id = id';
                      fn = getAt s.at x;
                    }
                  ];
                  bad = w.bad;
                }
              ) (W.leaf x) (filter (s: isAttrs x && x ? ctor && x.ctor == s.ctor) slots);
            decls = filter (x: !(isAttrs x && x ? body && !(x ? ctor))) (map (w: w.value) ws);
            fields = [
              "emits"
              "binds"
              "suppresses"
            ];
            found = program.codomainBreaches (removeAttrs contract [ "terminals" ]) decls;
            shapeBad = filter (b: b.field == "shape") found;
            breaches = filter (b: b.names != [ ]) (
              map (field: {
                inherit field;
                names = map (b: b.delta) (filter (b: b.field == field) found);
              }) fields
            );
          in
          if shapeBad != [ ] && (W.combine ws).bad != [ ] then
            refuse "rule-codomain" {
              message = "the rule's output holds ${(head (W.combine ws).bad).why} at ${builtins.toJSON (head (W.combine ws).bad).pos}";
            }
          else if shapeBad != [ ] then
            refuse "rule-codomain" {
              message = "the rule's output holds ${(head shapeBad).delta}; gen-program's rows know ${builtins.toJSON program.ctorNames}";
            }
          else if breaches != [ ] then
            refuse "codomain-breach" {
              inherit breaches;
              message = "the rule's output breached the codomain declared at its registration: ${
                builtins.concatStringsSep "; " (map (b: "${b.field} lacks ${builtins.toJSON b.names}") breaches)
              }";
            }
          else
            ok (W.combine ws // { value = map (w: w.value) ws; });

      applyTerminal =
        id: fn: args:
        # THE TERMINAL CALLING CONVENTION is the hosted evaluator's (Den v1: `spec.instantiate (mkArgs spec)`):
        # the callback receives the whole terminal argument set. It is NOT the rule door's coordinate narrowing.
        # Where Nix itself would abort the application, the door refuses by name instead.
        let
          p = W.patternOf fn;
          given = if isAttrs args then attrNames args else [ ];
          r =
            if p.kind == "formals" then
              let
                missing = filter (n: !(args ? ${n})) p.required;
                unexpected = filter (n: !(p.formals ? ${n})) given;
              in
              if missing != [ ] then
                refuse "required-coordinate-absent" {
                  inherit missing;
                  message = "the terminal callback requires argument(s) ${builtins.toJSON missing} the terminal does not pass";
                }
              else if p.closed && unexpected != [ ] then
                refuse "terminal-args-unexpected" {
                  inherit unexpected;
                  message = "the terminal callback's closed pattern does not accept argument(s) ${builtins.toJSON unexpected} the terminal passes; add `...` to accept them";
                }
              else
                ok args
            else if p.kind == "open" then
              ok args
            else if given != [ ] then
              refuse "terminal-args-unexpected" {
                unexpected = given;
                message = "the terminal callback takes no arguments (`{ }:`), and the terminal passes ${builtins.toJSON given}";
              }
            else
              ok { };
        in
        if args == null then
          refuse "terminal-args-absent" {
            inherit id;
            message = "the id names a declared terminal slot; the terminal applies it with its own `args`";
          }
        else if !W.isCallable fn then
          refuse "terminal-not-callable" {
            inherit id;
            message = "the declared terminal slot holds a ${builtins.typeOf fn}, not a callback";
          }
        else if r ? left then
          r
        else
          ok {
            output = fn r.right;
            scope = { };
          };
      # the dispatch exists only on a planned door; a `captured` call and every call to an unplanned door are
      # the base door body
      self =
        call:
        if plan == null || (call.captured or null) != null || !builtins.isString call.id then
          compute call
        else if memo ? ${call.id} then
          # `args` at a root id is the base door's refusal (`not-a-terminal-slot`), never the row's firing
          let
            n = if (call.args or null) != null then null else memoNode call.id call.context call.sources;
          in
          if n != null then n.res else compute call
        # A rule asked for by its identifier alone. A row holds it as applied in the row's own context, and a root
        # that takes less than the rules inside it has one row for several places, so the row may not answer.
        else if (call.args or null) == null then
          compute call
        else
          let
            dd = decode call.id;
            par = if dd != null && dd ? nested then nodeOf call dd else null;
          in
          if par == null || !(par.res ? right) then compute call else terminalFast call dd par;
      # THE PLANNED TERMINAL: one decode of the id, the parent node's own scope; no registry walk
      terminalFast =
        call: dd: par:
        let
          chain = recorded dd;
          rb = foreign chain call.sources;
          isSlot = builtins.any (s: builtins.tail dd.nested.position == s.at) par.slots;
          fn = par.res.right.scope.${call.id} or null;
        in
        if rb != [ ] then
          refuse "source-rebound" {
            coordinate = head rb;
            recorded = chain.${head rb};
            found = call.sources.${head rb} or null;
            message = "the nested closure was written for coordinate ${head rb} from ${chain.${head rb}}, and this context supplies it from ${
              toString (call.sources.${head rb} or "nowhere")
            }";
          }
        else if !isSlot || fn == null then
          compute call
        else
          applyTerminal call.id fn call.args;
      compute =
        {
          id,
          context,
          sources,
          captured ? null,
          args ? null,
        }:
        let
          d = decode id;
          terminal =
            d ? nested
            && reg != null
            && reg.codomain != "guard"
            && builtins.any (s: builtins.tail d.nested.position == s.at) (slotsOf reg.codomain);
          # the received sources in refId's domain (gen-identity's `<kind>:<sha256 hex>`), checked by
          # refId itself before any nested identifier is minted from them
          srcCheck = T.refId {
            nested = {
              outer = rootId;
              sources = intersectAttrs got.right sources;
              position = [ ];
              reads = null;
            };
          };
          root = rootOf d;
          rootId = builtins.toJSON root;
          # a closure the loader met is registered at the root by its id; one met in a module function's
          # result, in the table of the aspect the module system applied it in, read along its site
          # (S1 arm (a)). Both are read on every lookup, so a record on the closure's own position is
          # read even when the root holds the id, along only the tables its site names
          site = sitePartsOf root;
          sitePos = builtins.elemAt site 1;
          prefixes = W.prefixKeys sitePos;
          atRoot = rootRecords rootId (W.siteKeys (head site) prefixes);
          collections = filter (k: lambdas ? ${k}) prefixes;
          held =
            if collections == [ ] || W.mountsOf cnf == [ ] then
              [ ]
            else
              let
                c = fromJSON (head collections);
              in
              W.tableAtOf (atRoot != [ ]) lambdas.${head collections} (builtins.genList (
                i: builtins.elemAt sitePos (i + builtins.length c)
              ) (builtins.length sitePos - builtins.length c)) rootId;
          # the root's record and the tables reached unite as one merge: one record, equal records, or
          # a refusal
          reached = if atRoot == [ ] && held == [ ] then publishedRecords rootId root else atRoot ++ held;
          conflicting = builtins.any (h: h != head reached) reached;
          reg = if reached == [ ] || conflicting then null else head reached;
          # The names this call supplies from another source than the nested node was written under. A rule or a
          # callback handed or recovered without its outer is held to the whole chain, since no level above is
          # asked. An aspect's function is held to what it recorded itself: gen-aspects hands an instance only the
          # names it takes, so the sources of the levels above are not in the call.
          rebound =
            if !(d ? nested) then
              [ ]
            else if terminal || captured != null && reg != null && reg.codomain != "guard" then
              foreign (recorded d) sources
            else
              foreign d.nested.sources sources;
          # The outer is re-applied from its own registration, so it is handed every name recorded along the
          # chain: a level that received less records less, and one above it may need more.
          fallback = self {
            id = d.nested.outer;
            context = intersectAttrs (recorded d) context;
            inherit sources;
          };
          fn =
            if d ? declared then
              reg.fn
            else if captured != null then
              captured
            else if terminal then
              recover d context
            else if fallback ? left then
              null
            else
              fallback.right.scope.${id} or null;
          p = W.patternOf fn;
          # UNPLANNED TERMINAL: positional recovery along the chain, each level re-applied once at its
          # recorded sources and its element selected; nothing re-lowered, no scope built
          recover =
            dn: ctx:
            let
              od = decode dn.nested.outer;
              # an outer with a published header is applied as the lowering read it, in one step
              outerFn =
                if od ? declared then
                  reg.fn
                else
                  let
                    v = recover od ctx;
                  in
                  if v ? __functor then W.publishedOf v else v;
              og =
                if outerFn == null then
                  null
                else
                  received (W.patternOf outerFn) (intersectAttrs dn.nested.sources ctx);
            in
            if og == null || og ? left then null else selectAt dn.nested.position (outerFn og.right);
          selectAt =
            q: v:
            if q == [ ] then
              v
            else
              selectAt (builtins.tail q) (
                if builtins.isInt (head q) then builtins.elemAt v (head q) else v.${head q}
              );
          # Nested identifiers: r′ = (outer, sources received, position, the inner's own reads).
          mode = {
            inherit cnf declared;
            strict = true;
            # A module function in the output is applied by the module system, under arguments the door
            # never holds, so a closure its result writes can be neither registered nor scoped: the
            # result passes the output's own check when applied, and a closure in it is refused by name.
            # The envelope is the loader's (defunctionalize.nix `moduleFn`), under its precondition.
            moduleFn =
              pos: f:
              { config, ... }:
              {
                imports = [
                  {
                    __functionArgs = prelude.functionArgs f;
                    # lazy and positional, as the loader's refusals are: a closure throws only when
                    # the merge forces its position, so the check adds no strictness (Section 3 (b))
                    __functor =
                      _: args:
                      (
                        (W.walk (
                          mode
                          // {
                            strict = false;
                            where = "gen-rules.mkApply: the closure registered under ${shortId rootId} returned a module function whose result";
                            idOf =
                              p: _:
                              throw "gen-rules.mkApply: guard-codomain: the closure registered under ${shortId rootId} returned a module function whose result holds a closure at ${builtins.toJSON p}; the door cannot register it, because it exists only under the module system's arguments. Write the closure in an attrset output, where it becomes a nested door node, or as a guard term.";
                            node =
                              _: r: _:
                              r;
                          }
                        )).configAt
                          { }
                          pos
                          (f args)
                      ).value;
                  }
                ];
              };
            idOf =
              pos: q:
              (T.refId {
                nested = {
                  outer = id;
                  sources = intersectAttrs got.right sources;
                  position = pos;
                  reads = if reg.codomain == "guard" then q.reads else W.ruleReads q;
                };
              }).right;
            node =
              condition: ref: q:
              if reg.codomain == "guard" then
                if q.kind == "open" && (declared != null || nodeKinds != null) then
                  aspects.guard (tm.all (
                    map tm.has (attrNames (intersectAttrs got.right sources)) ++ [ condition ]
                  )) ref
                  // {
                    __openDomain =
                      if declared == null then
                        nodeKinds
                      else if nodeKinds == null then
                        declared
                      else
                        builtins.filter (k: builtins.elem k nodeKinds) declared;
                  }
                else
                  aspects.guard (tm.all (
                    map tm.has (attrNames (intersectAttrs got.right sources)) ++ [ condition ]
                  )) ref
              else
                {
                  when = tm.all (map tm.has (attrNames (intersectAttrs got.right sources)) ++ [ condition ]);
                  body = ref;
                  inherit (reg.codomain) emits binds suppresses;
                };
          };
          # A rule body that binds nothing receives nothing, as `{ }:` does: what the context holds beside may
          # not enter the identifiers of the rules inside it.
          got = if reg.codomain != "guard" && p.bindsNothing or false then ok { } else received p context;
          lowered =
            if reg.codomain == "guard" then
              lowerGuard mode (fn got.right)
            else
              lowerRule reg.codomain mode (fn got.right);
        in
        if root == null then
          refuse "not-a-registration" {
            id = if builtins.isString id then shortId id else builtins.typeOf id;
            message = "the door resolves registration identifiers (refId's `declared`/`nested` records); ${
              if builtins.isString id then shortId id else "a ${builtins.typeOf id}"
            } is not one";
          }
        else if reached != [ ] && conflicting then
          refuse "duplicate-registration" {
            inherit id;
            tables = builtins.length reached;
            message = "${toString (builtins.length reached)} tables on the closure's own position register ${rootId}, with records that differ; a registration identifier names one closure";
          }
        else if reg == null then
          refuse "unregistered" {
            inherit id;
            message = "no closure is registered under ${rootId}; the framework's loader registers each closure it lowers. It does not search a set holding `outPath` and `drvPath` with `type = \"derivation\"`, which it takes for a package: where the closure is written under such a set, rename one of those keys, or write the package in a class's content, `meta` or a data key";
          }
        else if rebound != [ ] then
          refuse "source-rebound" {
            coordinate = head rebound;
            recorded = (recorded d).${head rebound};
            found = sources.${head rebound} or null;
            message = "the nested closure was written for coordinate ${head rebound} from ${(recorded d).${head rebound}}, and this context supplies it from ${
              toString (sources.${head rebound} or "nowhere")
            }";
          }
        else if d ? nested && captured == null && !terminal && fallback ? left then
          fallback
        else if fn == null then
          refuse "unregistered" {
            inherit id;
            message = "re-applying the outer did not produce a closure at ${builtins.toJSON d.nested.position}";
          }
        else if terminal && args == null then
          refuse "terminal-args-absent" {
            inherit id;
            message = "the id names a declared terminal slot; the terminal applies it with its own `args`";
          }
        else if terminal then
          applyTerminal id fn args
        else if args != null then
          refuse "not-a-terminal-slot" {
            inherit id;
            message = "`args` is the terminal's; this id names no declared terminal slot";
          }
        else if got ? left then
          got
        else if lowered ? left then
          lowered
        else if lowered.right.found != [ ] && srcCheck ? left then
          refuse "source-identity-malformed" {
            inherit id;
            witness = srcCheck.left;
            message = "the context's sources must be gen-identity identities (`<kind>:<sha256 hex>`) before a nested closure can be named from them; mint them with `hashIdentity`";
          }
        else
          ok {
            output = lowered.right.value;
            scope = listToAttrs (
              map (x: {
                name = x.id;
                value = x.fn;
              }) lowered.right.found
            );
          };
    in
    self;
in
{
  inherit mkApply decode terminalSlots;
}
