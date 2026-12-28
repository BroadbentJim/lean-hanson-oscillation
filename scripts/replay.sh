#!/usr/bin/env bash
# Run under lake env from a built source tree.
set -euo pipefail
export LEAN_NUM_THREADS=1
for file in Hanson/*.lean Main/*.lean; do
  module=${file%.lean}
  module=${module//\//.}
  leanchecker -v "$module"
  echo "passed $module"
done
# The root name is also a prefix. Fresh mode selects only that root
# and replays its full transitive environment from scratch.
leanchecker --fresh -v Main
echo "passed Main --fresh"