#!/usr/bin/env bash
# Check only the correctness and conditional security library, including every
# local dependency. With --clean use a new build directory and reuse Mathlib.
set -euo pipefail
cd "$(dirname "$0")"
modules=(Prob ReedMuller Prelim SchemeDefs Construction PaperAlgorithm WallaceBoot Trace
         KeyTranscript Correctness PaperSize PaperTables
         IndCpa Security Sizes Observed LeveledReuse TableGrowth Sampling Learning Paper)
case "${1:-}" in
  --clean)
    work=$(mktemp -d .lake/paper-XXXXXXXX)
    echo "Building a clean copy in $work"
    mkdir -p "$work"/{.lake,RMCompactHE}
    ln -s "$(realpath .lake/packages)" "$work/.lake/packages"
    cp lakefile.toml lake-manifest.json lean-toolchain CheckPaper.lean "$work/"
    for m in "${modules[@]}"; do
      cp "RMCompactHE/$m.lean" "$work/RMCompactHE/"
    done
    cd "$work"
    ;;
  "") ;;
  *) echo "Usage: $0 [--clean]" >&2; exit 2 ;;
esac

time lake build RMCompactHE.Paper
report=$(mktemp .lake/axioms-XXXXXXXX)
time lake env lean CheckPaper.lean | tee "$report"
targets=("${modules[@]/#/RMCompactHE.}")
# Fail if the replay list ever omits a new local import, or contains stale ones.
diff -u <(printf '%s\n' "${targets[@]}" | sort) <(grep '^RMCompactHE\.' "$report" | sort)
# Each checker loads a Lean environment. Keep only one in memory at a time.
replay_paper_modules() {
  for target in "${targets[@]}"; do
    lake env leanchecker -v "$target" || return $?
  done
}
time replay_paper_modules
