#!/usr/bin/env bash
# Inspect the current source and a completed CLEAN=1 REPLAY=1 transcript.
set -euo pipefail
cd "$(dirname "$0")/.."
log=${1:-build.log}
if grep -nE '\b(sorry|sorryAx|admit|axiom|unsafe|opaque|extern|implemented_by|native_decide|run_tac|run_cmd|elab|macro|set_option|initialize|postulate|constant)\b|^\s*partial\b|#eval|#reduce' *.lean Hanson/*.lean Main/*.lean; then
  echo 'Review flagged Lean source' >&2
  exit 1
else
  status=$?
  [[ "$status" == 1 ]] || exit "$status"
fi
for name in theorem12_proved theorem12_sSup transfer StableMatrix.commutes Logic.Formula.uc Logic.stable_commutes Logic.norm_stable Logic.radial_dl Logic.baseBanach KM.norm_matrix KM.left KM.round_cone KM.taper KM.taper_mix KM.approximate KM.eigen KM.exponent KM.Ray.power KM.noIdem KM.power_exists KM.select KM.estimates KM.embedding KM.separableKM km_iff krivineMaurey hereditary proposition62 theorem11_local theorem11_proved theorem11_sSup theorem11_affine; do
  grep -Fx "'Hanson.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"
done
grep -Fx 'lake build exit 0' "$log"
grep -Fx 'lake env lean Audit.lean exit 0' "$log"
for file in Hanson/*.lean Main/*.lean; do
  module=${file%.lean}
  grep -Fx "passed ${module//\//.}" "$log"
done
grep -Fx 'passed Main --fresh' "$log"
grep -Fx 'isolated replay exit 0' "$log"