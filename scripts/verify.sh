#!/usr/bin/env bash
# Run in a fresh checkout after installing the pinned Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
(
  lean --version
  lake exe cache get
  git -C .lake/packages/mathlib rev-parse HEAD
  lake build
  echo 'lake build exit 0'
  lake env lean Audit.lean
  echo 'lake env lean Audit.lean exit 0'
  lake env bash scripts/replay.sh
  echo 'isolated replay exit 0'
) 2>&1 | tee portable.log
bash scripts/audit-log.sh portable.log