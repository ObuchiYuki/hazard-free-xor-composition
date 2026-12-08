#!/bin/bash
# Local build against a prebuilt Mathlib (same rev as lakefile.toml), without lake.
# CI uses `lake exe cache get && lake build` instead.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH=$HOME/.elan/bin:$PATH
mkdir -p "$HERE/.build/HazardFree"
if [ ! -s "$HERE/.build/LEAN_PATH.base" ]; then
  # MATHLIB_PREBUILT: a lake project with Mathlib at the pinned rev already built.
  OAI=${MATHLIB_PREBUILT:?set MATHLIB_PREBUILT to a built lake project with the same Mathlib rev}
  (cd "$OAI" && lake env printenv LEAN_PATH 2>/dev/null) > "$HERE/.build/LEAN_PATH.base"
fi
export LEAN_PATH="$(cat "$HERE/.build/LEAN_PATH.base"):$HERE/.build"
cd "$HERE"
if [ $# -eq 0 ]; then
  set -- Statement K3 Formula Refine Hastad Simplify Compose Block Xor Balance Tests TestsHF WStatement Charge Assemble Survival Birth BirthBound WCompose BalanceDepth WMain HFExist XorFormula WExplicit WClosed TestsW TestsXor4 AuditFix SStatement LhfBasic TheoremS CheckW2 PaperBridge SPrime CheckW3 RestrictSub PaperQuant TestsS CheckW4 Challenge Axioms
fi
for m in "$@"; do
  echo "== $m"
  nice -n 10 lean --threads=4 --root="$HERE" -o "$HERE/.build/HazardFree/$m.olean" "HazardFree/$m.lean" 2>&1
done
