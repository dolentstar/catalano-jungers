#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
  lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Tactic.Ring Mathlib.Tactic.Linarith \
    Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Group.Finset.Basic
fi
lake build CJ
output=$(lake env lean -t0 Audit.lean)
printf '%s\n' "$output"
python3 checks/audit.py <<< "$output"
for check in check inverse subsets maxima words covers; do
  python3 -B "checks/$check.py"
done
