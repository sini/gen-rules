# The door: Reynolds 1972 §6's one `apply` function, interpreting the records `defunctionalize` wrote.
# The ONLY place in gen a closure is applied (design Q8 (c′)). Its call is the unifying spec's (§2.8):
#   { id; context; sources; captured ? null; args ? null; } -> Either { output; scope; }
# (`args` is a terminal's: the call that applies a declared terminal slot, `terminalSlots` below)
# and every refusal is a value (`{ left = { code; witness; }; }`), never a throw (ADR-0025 item 1).
{
  T,
  hashIdentity,
  aspects,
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
  # a declared site, `siteOf`'s encoding: the module key, then the position
  rxSite = "\\[${jstr},\\[(${jseg}(,${jseg})*)?]]";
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
      # PROTOTYPE SWITCH (oha3p proto, scratch only): the per-record door-output identity.
      # b4m = the application minted once, each record over [application route occurrence];
      # b4m1 = b4m, except a sole index-route record's id is the application mint itself.
      # holes = a `null` list element is a hole: counted in the declaring index, emitting nothing.
      outputIdentity ? "b4m",
      holes ? true,
    }:
    let
      # THE PLANNED DOMAIN: `plan = { body; at = [ { context; sources; } ]; }`, the value the framework fires.
      # Root ids from the admitted body's door clauses; one memo per root, keyed by the root's RECEIVED source
      # projection. A row whose key cannot be formed (a throw, or outside refId's domain) is unplanned, so an
      # unrelated row never decides another row's answer. The memo lives in this door's closure only.
      recvNames =
        rid:
        let
          p0 = W.patternOf lambdas.${rid}.fn;
        in
        if p0.kind == "formals" then
          attrNames p0.formals
        else if p0.kind == "open" then
          declared
        else
          [ ];
      projKey =
        names: srcs:
        let
          s0 = if names == null then srcs else intersectAttrs (genAttrs names (_: null)) srcs;
          chk = T.refId {
            nested = {
              outer = "k";
              sources = s0;
              position = [ ];
              reads = null;
            };
          };
        in
        if chk ? left then null else builtins.toJSON s0;
      planIds =
        if plan == null then
          [ ]
        else
          filter
            (rid: lambdas ? ${rid} && isAttrs lambdas.${rid}.codomain && slotsOf lambdas.${rid}.codomain != [ ])
            (
              map (c: c.body.id) (
                filter (c: isAttrs c && c ? body && (c.body.__bodyTerm or null) == "Ref") plan.body.clauses
              )
            );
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
              names = recvNames rid;
              rslots = slotsOf lambdas.${rid}.codomain;
            in
            {
              inherit names;
              rows = listToAttrs (
                concatMap (
                  row:
                  let
                    k = builtins.tryEval (projKey names row.sources);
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
        rid: srcs:
        let
          m = memo.${rid};
          k = projKey m.names srcs;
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
          memoNode o call.sources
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
            w = (W.walk mode).aspectAt [ ] v;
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
      lowerRule = lowerRuleAt null;
      # oha3p b4n: `at` gives each element's DECLARING position (holes counted, a keyed name), so a
      # nested closure or a terminal slot is registered where the author wrote it, never at the merged
      # index. `recover`'s `selectAt` re-reads the raw return by that same position.
      lowerRuleAt =
        at: contract: mode: v:
        if !isList v then
          refuse "rule-codomain" {
            message = "a rule closure returns a list of declarations, or a keyed attrset of records; this one returned a ${builtins.typeOf v}";
          }
        else if terminalSlots contract ? left then
          (terminalSlots contract)
        else
          let
            ws = builtins.genList (
              i:
              let
                x = builtins.elemAt v i;
                pi = if at == null then i else builtins.elemAt at i;
              in
              if W.isCallable x then (W.walk mode).aspectAt [ pi ] x else lowerSlots pi x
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
          if shapeBad != [ ] then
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
            n = if (call.args or null) != null then null else memoNode call.id call.sources;
          in
          if n != null then n.res else compute call
        else if lambdas ? ${call.id} then
          compute call
        else
          let
            dd = decode call.id;
            par = if dd != null && dd ? nested then nodeOf call dd else null;
          in
          if par == null || !(par.res ? right) then
            compute call
          else if (call.args or null) == null then
            if par.side ? ${call.id} then par.side.${call.id}.res else compute call
          else
            terminalFast call dd par;
      # THE PLANNED TERMINAL: one decode of the id, the parent node's own scope; no registry walk
      terminalFast =
        call: dd: par:
        let
          rb = filter (n: (call.sources.${n} or null) != dd.nested.sources.${n}) (
            attrNames dd.nested.sources
          );
          isSlot = builtins.any (s: builtins.tail dd.nested.position == s.at) par.slots;
          fn = par.res.right.scope.${call.id} or null;
        in
        if rb != [ ] then
          refuse "source-rebound" {
            coordinate = head rb;
            recorded = dd.nested.sources.${head rb};
            found = call.sources.${head rb} or null;
            message = "the nested closure was written for coordinate ${head rb} from ${dd.nested.sources.${head rb}}, and this context supplies it from ${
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
          sitePos =
            let
              s = root.declared.site;
            in
            if match rxSite s != null then builtins.elemAt (fromJSON s) 1 else [ ];
          collections = filter (k: lambdas ? ${k}) (W.prefixKeys sitePos);
          held =
            if collections == [ ] || W.mountsOf cnf == [ ] then
              [ ]
            else
              let
                c = fromJSON (head collections);
              in
              W.tableAtOf (lambdas ? ${rootId}) lambdas.${head collections} (builtins.genList (
                i: builtins.elemAt sitePos (i + builtins.length c)
              ) (builtins.length sitePos - builtins.length c)) rootId;
          # the root's record and the tables reached unite as one merge: one record, equal records, or
          # a refusal
          reached = (if lambdas ? ${rootId} then [ lambdas.${rootId} ] else [ ]) ++ held;
          conflicting = builtins.any (h: h != head reached) reached;
          reg = if reached == [ ] || conflicting then null else head reached;
          # The nested node's recovered context: the outer's received coordinates by their sources.
          rebound =
            if d ? nested then
              filter (n: (sources.${n} or null) != d.nested.sources.${n}) (attrNames d.nested.sources)
            else
              [ ];
          fallback = self {
            id = d.nested.outer;
            context = intersectAttrs d.nested.sources context;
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
              outerFn = if od ? declared then reg.fn else recover od ctx;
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
                    __functionArgs = builtins.functionArgs f;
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
                        )).aspectAt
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
                  inherit (q) reads;
                };
              }).right;
            node =
              condition: ref: q:
              if reg.codomain == "guard" then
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
          got = received p context;
          raw = fn got.right;
          # ── oha3p: THE DECLARED RETURN. A list (a `null` element a hole when `holes`), or a keyed
          # attrset of records. Only each element's WHNF and its `ctor` presence are read, never payload.
          isRecord = x: isAttrs x && x ? ctor;
          keyedBad = filter (k: !(isRecord raw.${k} || W.isCallable raw.${k})) (attrNames raw);
          shaped =
            if isList raw then
              let
                es = builtins.genList (i: {
                  inherit i;
                  v = builtins.elemAt raw i;
                }) (builtins.length raw);
                kept = if holes then filter (e: e.v != null) es else es;
              in
              {
                list = map (e: e.v) kept;
                occ = map (e: {
                  route = "index";
                  at = e.i;
                }) kept;
              }
            else if isAttrs raw && !W.isCallable raw then
              {
                list = map (k: raw.${k}) (attrNames raw);
                occ = map (k: {
                  route = "key";
                  at = k;
                }) (attrNames raw);
              }
            else
              null;
          lowered =
            if reg.codomain == "guard" then
              lowerGuard mode raw
            else if shaped == null then
              refuse "rule-codomain" {
                message = "a rule closure returns a list of declarations, or a keyed attrset of records; this one returned a ${builtins.typeOf raw}";
              }
            else if !isList raw && keyedBad != [ ] then
              refuse "rule-codomain" {
                key = head keyedBad;
                message = "a keyed return's value under '${head keyedBad}' is not a record; a single record is returned as a one-element list";
              }
            else
              lowerRuleAt (map (o: o.at) shaped.occ) reg.codomain mode shaped.list;
          # ── oha3p b4m: the door-output identity. The application is minted ONCE (registration and the
          # received coordinates' SOURCES, never their values); each record over [application route
          # occurrence]. A DECLARED PRICE (ADR-0025 item 1): `occurrence` is forced to check it is a
          # string, so an uncatchable error inside a computed `occurrence` aborts the caller.
          gotNames = attrNames got.right;
          noSrc = filter (n: (sources.${n} or null) == null) gotNames;
          appMint = hashIdentity "door-application" [ "registration" "sources" ] (
            l:
            {
              registration = id;
              sources = intersectAttrs got.right sources;
            }
            .${l}
          );
          originOf =
            o:
            if !(o ? occurrence) then
              null
            else
              let
                k = builtins.tryEval o.occurrence;
              in
              if k.success && builtins.isString k.value then k.value else false;
          outRecs = filter isRecord lowered.right.value;
          origins = filter builtins.isString (map originOf outRecs);
          dupOrigins =
            let
              g = builtins.groupBy (k: k) origins;
            in
            filter (k: builtins.length g.${k} > 1) (attrNames g);
          sole = outputIdentity == "b4m1" && builtins.length outRecs == 1;
          mintOcc =
            route: occurrence:
            if sole && route == "index" then
              { minted = appMint; }
            else
              {
                minted = hashIdentity "door-occurrence" [ "application" "route" "occurrence" ] (
                  l:
                  {
                    application = appMint;
                    inherit route occurrence;
                  }
                  .${l}
                );
              };
          outputMint =
            i: o:
            let
              k = originOf o;
              e = builtins.elemAt shaped.occ i;
            in
            if noSrc != [ ] then
              {
                unmintable = "the closure received coordinate(s) ${builtins.toJSON noSrc} with no source identity; a door output is identified by its sources, never by values";
              }
            else if k == false then
              { unmintable = "the record's `occurrence` does not evaluate to a string"; }
            else if k != null && builtins.elem k dupOrigins then
              {
                unmintable = "two records of one application carry the occurrence ${builtins.toJSON k}; an occurrence names one record, so the pair is refused, never collapsed";
              }
            else if k != null then
              mintOcc "origin" k
            else
              mintOcc e.route e.at;
          withMints =
            v:
            builtins.genList (
              i:
              let
                o = builtins.elemAt v i;
              in
              if isRecord o then o // { __mint = outputMint i o; } else o
            ) (builtins.length v);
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
            message = "no closure is registered under ${rootId}; the framework's loader registers each closure it lowers";
          }
        else if rebound != [ ] then
          refuse "source-rebound" {
            coordinate = head rebound;
            recorded = d.nested.sources.${head rebound};
            found = sources.${head rebound} or null;
            message = "the nested closure was written for coordinate ${head rebound} from ${
              d.nested.sources.${head rebound}
            }, and this context supplies it from ${toString (sources.${head rebound} or "nowhere")}";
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
            output = if reg.codomain == "guard" then lowered.right.value else withMints lowered.right.value;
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
