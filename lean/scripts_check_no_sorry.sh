#!/usr/bin/env bash
# Zero-escape-hatch gate: fails if any proof escape hatch or same-line : Prop := True stub appears in project sources.
# Usage: ./scripts_check_no_sorry.sh [dir]   (run from the Lean project root)
set -euo pipefail
dir="${1:-RMCompactHE}"
rc=0
matches="$(grep -RnE '\b(sorry|admit)\b|^\s*axiom\s|native_decide|:\s*Prop\s*:=\s*True\b|^import\s+Mathlib\s*$' --include='*.lean' "$dir" RMCompactHE.lean)" || rc=$?
if [ "$rc" -eq 0 ]; then
  printf '%s\n' "$matches" >&2
  echo "FAIL: proof escape hatch found (sorry/admit/axiom/native_decide/: Prop := True/bare import Mathlib)" >&2
  exit 1
elif [ "$rc" -ne 1 ]; then
  echo "FAIL: grep failed with exit code $rc" >&2
  exit "$rc"
fi
echo "OK: no sorry/admit/axiom/native_decide/: Prop := True/bare import Mathlib in $dir"
