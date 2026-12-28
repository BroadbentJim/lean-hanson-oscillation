#!/usr/bin/env bash
# From this audit folder, supply the path of a built copy of the reviewed package.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Pass a built Lake package directory}"
tmp=$(mktemp -d)
cp "$here/CrossCheck.lean" "$tmp/"
lake env lean --root="$tmp" -o "$tmp/CrossCheck.olean" "$tmp/CrossCheck.lean" | tee "$tmp/axioms.txt"
for name in closedCopy limits restricted ballDistance uniformClosure; do
  grep -Fxq "'Independent.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/axioms.txt"
done
export LEAN_PATH="$(lake env printenv LEAN_PATH):$tmp"
LEAN_NUM_THREADS=1 leanchecker -v CrossCheck
echo "CrossCheck passed. Temporary artifacts in $tmp"