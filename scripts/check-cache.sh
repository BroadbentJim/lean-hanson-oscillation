#!/usr/bin/env bash
# Run from WSL with the Enflo build cache. Only the new package is built.
set -euo pipefail
cd "$(dirname "$0")/.."
log="$PWD/build.log"
(
base="${ENFLO_BUILD:-$HOME/enflo-roundness-build}"
export PATH="$base/lean-4.36.0-linux/bin:$base/local/usr/bin:$PATH"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
cache="$base/project36/.lake/packages"
lean --version
build="$base/hanson-main-build"
if [[ "${CLEAN:-0}" == 1 ]]; then
  build=$(mktemp -d "$base/hanson-main-clean.XXXXXXXX")
fi
echo "Build directory $build"
mkdir -p "$build/.lake" "$build/Hanson" "$build/Main"
if [[ ! -e "$build/.lake/packages" ]]; then ln -s "$cache" "$build/.lake/packages"; fi
if [[ "$(git -C "$build/.lake/packages/mathlib" rev-parse HEAD)" != fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]; then
  echo "Cached mathlib revision does not match lake-manifest.json." >&2
  exit 1
fi
git -C "$build/.lake/packages/mathlib" rev-parse HEAD
cp lean-toolchain lakefile.toml lake-manifest.json "$build/"
cp Hanson/*.lean "$build/Hanson/"
cp Main/*.lean "$build/Main/"
cp Main.lean Hanson.lean Audit.lean "$build/"
mkdir -p "$build/scripts"
cp scripts/replay.sh "$build/scripts/"
cd "$build"
if (( $# )); then
  lake build "$@"
else
  lake build
  echo "lake build exit 0"
  lake env lean Audit.lean
  echo "lake env lean Audit.lean exit 0"
  if [[ "${REPLAY:-0}" == 1 ]]; then
    lake env bash scripts/replay.sh
    echo "isolated replay exit 0"
  fi
fi
) 2>&1 | tee "$log"
