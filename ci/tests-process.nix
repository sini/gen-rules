# THE PER-PROCESS COST PLANE (den-hoag-0f82s T3, specs/0f82s-classkey-lift-carrier-v0.3.md). Each cell
# in `tests-process-cells.nix` runs in its own evaluator process with the evaluator's statistics on,
# and the runner reads thunks and `gc.totalBytes` per aspect: `(T(80) − T(40)) / 40`, with
# `T(40) − T(20)` as the linearity control. As `apps.<system>.tests-process` it calls the
# `nix-instantiate` on PATH, and gen-harness's `ci --tests-process` runs it in every column of
# `evaluators.yml`. Locally:
#   nix develop ./ci --command ci --tests-process
#
# THE CEILINGS (fixed numbers, never re-measured bounds). Each is main's per-aspect figure on this
# file, measured at gen-rules f7a3dde with gen-aspects c15649c and gen-merge cd48bff9 under Nix 2.35.6
# (the ci lock's Nix 2.36.0 reads the same thunks and bytes within 3 B a row), plus the spec's admission:
#   free      main 11577 t / 809692 B,  ceiling +56 t / +4052 B
#   static    main 11602 t / 811015 B,  ceiling +61 t / +4692 B
#   liftE     main 20925 t / 1438604 B, ceiling +1121 t / +72170 B (borrowed from the in-tree carrier)
#   cliff     main's `free`,            ceiling +154 t / +11609 B (borrowed from the in-tree guard)
#   listHeld  main 12109 t / 847933 B,  ceiling +154 t / +11609 B (borrowed)
#   freeM     the module-count cell: the per-aspect difference from main at m = 16 equals the one at
#             m = 1 (main 11577 t / 809692 B at m = 1, 11592 t / 811073 B at m = 16), exactly in
#             thunks and within 256 B in bytes (main's own byte slope moves by up to 2.4 KB between
#             steps, and the difference moved 15 B on Nix 2.35.6 and 89 B on 2.36.0, so bytes are read at
#             that resolution)
# The ceilings gate upstream Nix only. Cost is evaluator-specific, so Determinate's and Lix's figures
# are printed, never compared with Nix's; a relock that moves a member pin re-anchors main's figures
# by measurement, with the move stated.
{ inputs, ... }:
{
  perSystem =
    { pkgs, ... }:
    {
      apps.tests-process.program = pkgs.writeShellScriptBin "tests-process" ''
        set -e
        export PATH=${
          pkgs.lib.makeBinPath [
            pkgs.coreutils
            pkgs.gnugrep
            pkgs.gnused
            pkgs.jq
          ]
        }:$PATH
        export cells=${./tests-process-cells.nix} rulesSrc=${./..}
        export aspectsSrc=${inputs.gen-aspects} mergeSrc=${inputs.gen-merge}
        export schemaSrc=${inputs.gen-aspects.inputs.gen-schema}
        export preludeSrc=${inputs.gen-prelude} identitySrc=${inputs.gen-identity}
        export algebraSrc=${inputs.gen-algebra} graphSrc=${inputs.gen-graph}
        export typesSrc=${inputs.gen-merge.inputs.gen-types} memoSrc=${inputs.gen-merge.inputs.gen-memo}
        export scopeSrc=${inputs.gen-scope} programSrc=${inputs.gen-program}
        TMPDIR=$(mktemp -d)
        export TMPDIR
        trap 'rm -rf "$TMPDIR"' EXIT
        cd "$TMPDIR"
        export NIX_STATE_DIR=$TMPDIR/nix-state NIX_LOG_DIR=$TMPDIR/nix-log
        version=$(nix-instantiate --version | sed -n 1p)
        echo "evaluator: $version"
        # A thunk count is defined only for a serial run (gen-harness `lib.serialEval`).
        # shellcheck disable=SC1091
        source ${inputs.gen-harness.lib.serialEval { inherit pkgs; }}
        serialEvalOptions "$(command -v nix-instantiate)" || {
          echo "tests-process: CONTROL FAILED: the serial options of $(command -v nix-instantiate) could not be resolved" >&2
          exit 2
        }
        case "$version" in
          *Lix* | *Determinate*) gated=0 ;;
          *) gated=1 ;;
        esac
        die() {
          echo "tests-process: FAILED at cell $1: $2" >&2
          exit 1
        }
        # at <arm> <n> [m]: one cell, its value checked; leaves `thunks` and `bytes` set. Statistics
        # that were not written die as COULD NOT MEASURE, never read as a count.
        at() {
          rm -f "$TMPDIR/stats"
          rc=0
          val=$(NIX_SHOW_STATS=1 NIX_SHOW_STATS_PATH="$TMPDIR/stats" nix-instantiate "''${SERIAL_EVAL[@]}" \
            --eval --strict --readonly-mode \
            --argstr arm "$1" --argstr n "$2" --argstr m "''${3:-1}" \
            --argstr rulesSrc "$rulesSrc" --argstr aspectsSrc "$aspectsSrc" --argstr mergeSrc "$mergeSrc" \
            --argstr schemaSrc "$schemaSrc" --argstr preludeSrc "$preludeSrc" --argstr identitySrc "$identitySrc" \
            --argstr algebraSrc "$algebraSrc" --argstr graphSrc "$graphSrc" --argstr typesSrc "$typesSrc" \
            --argstr memoSrc "$memoSrc" --argstr scopeSrc "$scopeSrc" --argstr programSrc "$programSrc" \
            "$cells" 2> "$TMPDIR/err") || rc=$?
          [ "$rc" -eq 0 ] || die "$1" "n=$2 m=''${3:-1}: expected exit 0, got $rc: $(tail -n 3 "$TMPDIR/err")"
          [ -s "$TMPDIR/stats" ] || die "$1" "n=$2: could not measure, no statistics written"
          thunks=$(jq -e .nrThunks "$TMPDIR/stats") || die "$1" "n=$2: could not measure, no nrThunks"
          bytes=$(jq -e .gc.totalBytes "$TMPDIR/stats") || die "$1" "n=$2: could not measure, no gc.totalBytes"
          case "$1" in
            liftE) ;;
            *) [ "$val" = "$2" ] || die "$1" "n=$2: read $val, expected $2" ;;
          esac
        }
        # slope <arm> [m]: per-aspect thunks and bytes over n = 40 → 80 (`st`, `sb`), the 20 → 40 step
        # checked linear in thunks
        slope() {
          at "$1" 20 "''${2:-1}"; t20=$thunks
          at "$1" 40 "''${2:-1}"; t40=$thunks b40=$bytes
          at "$1" 80 "''${2:-1}"; t80=$thunks b80=$bytes
          [ $((2 * (t40 - t20))) -eq $((t80 - t40)) ] \
            || die "$1" "thunks are not linear in n: $t20 / $t40 / $t80 at n = 20 / 40 / 80"
          st=$(((t80 - t40) / 40)) sb=$(((b80 - b40) / 40))
          echo "$1''${2:+ m=$2}: $st thunks / $sb bytes per aspect"
        }
        ceiling() {
          if [ "$gated" -eq 1 ]; then
            [ "$st" -le "$2" ] || die "$1" "$st thunks per aspect, above the ceiling $2"
            [ "$sb" -le "$3" ] || die "$1" "$sb bytes per aspect, above the ceiling $3"
          fi
        }
        slope free; ceiling free $((11577 + 56)) $((809692 + 4052))
        slope static; ceiling static $((11602 + 61)) $((811015 + 4692))
        slope liftE; ceiling liftE $((20925 + 1121)) $((1438604 + 72170))
        slope cliff; ceiling cliff $((11577 + 154)) $((809692 + 11609))
        slope listHeld; ceiling listHeld $((12109 + 154)) $((847933 + 11609))
        slope freeM 1; t1=$st b1=$sb
        slope freeM 16; t16=$st b16=$sb
        if [ "$gated" -eq 1 ]; then
          d1=$((t1 - 11577)) d16=$((t16 - 11592))
          [ "$d1" -eq "$d16" ] || die freeM "the difference from main grows with modules: $d1 thunks at m = 1, $d16 at m = 16"
          e1=$((b1 - 809692)) e16=$((b16 - 811073))
          de=$((e16 - e1))
          [ "''${de#-}" -le 256 ] || die freeM "the byte difference from main moves with modules: $e1 at m = 1, $e16 at m = 16"
        fi
        echo "tests-process: all cells passed (ceilings gated: $gated)"
      '';
    };
}
