# Standalone (non-flake) entry — the L1 shim. Flake consumers should use the `.lib` output.
#
# THREE CHANNELS, ONE PRECEDENCE, AND NONE OF THEM IS A PROBE. A named formal per dependency wins;
# the `inputs` bag is next, tested by attrset membership so a supplied-but-throwing value throws as
# ITSELF rather than falling back; the default is resolved from `./flake.lock`, read as local data.
# An argument this root does not declare is refused by name through the shared check
# (`prelude.checkOptions`), catchably and before any dependency is forced: loud, never a silent drop.
# The accepted set is the root's own formals (`functionArgs entry`), so it cannot drift from them.
#
# THE PIN SOURCE IS THE ROOT `flake.lock`, NOT `ci/flake.lock` (ADR-0037 as amended 2026-09-15): a
# library's dependency graph and its test/oracle graph are SEPARATE.
#
# `src` AND `dep` ARE FORMALS, NOT `let` BINDINGS, AND THAT IS THE INJECTABLE RESOLVER SEAM. `src` is
# the only expression here that fetches; a caller supplying `src = segs: throw "…"` makes fetching
# IMPOSSIBLE for that application rather than merely absent.
#
# The `let` is OUTSIDE the lambda because a formal's default is evaluated in the FORMAL scope, which
# does not see a `let` in the body.
let
  lock = builtins.fromJSON (builtins.readFile ./flake.lock);
  # A direct edge IS the node key; a `follows` value is a PATH resolved segment by segment from this
  # lock's own root. It takes its lock as an argument, so a cell can drive this exact binding on a
  # fixture where the two rules disagree by construction.
  resolve =
    lock:
    let
      following =
        node: inp:
        let
          v = (lock.nodes.${node}.inputs or { }).${inp};
        in
        if builtins.isString v then v else builtins.foldl' following lock.root v;
    in
    segs: builtins.foldl' following lock.root segs;
  # `fetch` IS THE SHIM'S WHOLE PATH-TO-STORE-PATH CONCERN, AND IT LEAVES THROUGH `wire`'s RECORD:
  # the resolver above, `node` (that resolver on this lock) and `locked` (a node's store path), so the
  # entry cells drive these exact bindings rather than a transcription of them.
  fetch = {
    inherit resolve;
    node = resolve lock;
    # A locked node's store path through the FIXED-OUTPUT form: once that path is valid, Nix returns it
    # without consulting its tarball cache. In a READ-WRITE evaluation `builtins.path` makes it valid:
    # upstream Nix, and Determinate with lazy trees on, leave a bare `fetchTarball` result unregistered,
    # so after `tarball-ttl` they re-check the URL on every eval (den #808). The fetch's own result is
    # what is returned: a read-only evaluation (`nix-instantiate --eval`) registers nothing, and
    # Determinate refuses to read the unregistered path `builtins.path` names there. `github` only, over
    # its exact key set; anything else refuses by name rather than falling back to `fetchTree`.
    locked =
      locked:
      if
        builtins.attrNames locked == [
          "lastModified"
          "narHash"
          "owner"
          "repo"
          "rev"
          "type"
        ]
        && locked.type == "github"
      then
        let
          tarball = builtins.fetchTarball {
            url = "https://github.com/${locked.owner}/${locked.repo}/archive/${locked.rev}.tar.gz";
            sha256 = locked.narHash;
          };
        in
        builtins.seq (builtins.path {
          name = "source";
          sha256 = locked.narHash;
          path = tarball;
        }) tarball
      else
        throw "gen-rules: a locked node of type `${toString (locked.type or null)}` with attributes ${toString (builtins.attrNames locked)} has no fixed-output form here; refusing rather than falling back to fetchTree";
  };
  accepted = builtins.attrNames (builtins.functionArgs entry);
  entry =
    {
      inputs ? { },
      src ? segs: fetch.locked lock.nodes.${fetch.node segs}.locked,
      # Arity dispatch, because a dependency's root is a function at a shim'd library and a bare value
      # at a leaf, and neither `import p` nor `import p { }` is total over both.
      dep ?
        segs:
        let
          v = import (src segs);
        in
        if builtins.isFunction v then v { } else v,
      # `wire` is the one channel that carries the formal-to-path map and the resolver OUT: a cell
      # injecting `dep = segs: segs` alongside `wire = args: args` reads both with nothing fetched.
      wire ?
        {
          deps,
          fetch,
          lock,
        }:
        import ./lib deps,
      # gen-prelude and gen-scope are not inputs of this root; they are gen-program's, reached through
      # its lock node, so gen-program, gen-merge and gen-aspects below are applied to one of each.
      prelude ?
        inputs.gen-prelude or (dep [
          "gen-program"
          "gen-prelude"
        ]),
      scope ?
        inputs.gen-scope or (dep [
          "gen-program"
          "gen-scope"
        ]),
      algebra ? inputs.gen-algebra or (dep [ "gen-algebra" ]),
      identity ? inputs.gen-identity or (dep [ "gen-identity" ]),
      # ★ A DEPENDENCY BUILT ON THE SUBSTRATE TAKES IT FROM ITS SIBLING FORMALS. `dep` would apply each
      # of these three to its OWN locked substrate and put a second gen-prelude, gen-scope, gen-algebra
      # or gen-merge instance in one evaluation; a formal's default may name a sibling formal, so each
      # default applies the member's root to THIS root's values instead. gen-program's root is
      # unapplied and takes all four; gen-merge and gen-aspects resolve their remaining inputs
      # (gen-types, gen-memo, gen-schema) from their own locks.
      merge ? inputs.gen-merge or (import (src [ "gen-merge" ]) { inherit prelude scope; }),
      program ?
        inputs.gen-program or (import (src [ "gen-program" ]) {
          inherit
            prelude
            scope
            algebra
            identity
            ;
        }),
      aspects ?
        inputs.gen-aspects or (import (src [ "gen-aspects" ]) {
          inherit
            prelude
            merge
            identity
            algebra
            ;
        }),
      select ?
        inputs.gen-select or (import (src [ "gen-select" ]) {
          inherit algebra;
        }),
      ...
    }@args:
    # THE CHECK RUNS FIRST, with this root's own resolved `prelude`, so an unknown argument is refused
    # before `forced` resolves or fetches any other dependency.
    builtins.seq (prelude.checkOptions "gen-rules" accepted args) (
      # THE BODY IS EAGER: `forced` reaches every wired dependency's root VALUE (WHNF, never a member), so a
      # default that cannot resolve is loud AT THE BOUNDARY rather than wherever a consumer first reaches
      # an attribute.
      let
        all = {
          inherit
            prelude
            scope
            algebra
            identity
            merge
            program
            aspects
            ;
        };
        deps = {
          inherit
            algebra
            identity
            aspects
            program
            merge
            prelude
            select
            ;
        };
        forced = builtins.deepSeq (builtins.mapAttrs (_: builtins.typeOf) all) null;
      in
      builtins.seq forced (wire {
        inherit deps fetch lock;
      })
    );
in
entry
