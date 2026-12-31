#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${MATHLIB_ROOT:?Point MATHLIB_ROOT at built mathlib4 v4.19.0}"
LEAN_PATH="$MATHLIB_ROOT/.lake/build/lib/lean"
for p in "$MATHLIB_ROOT"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
export LEAN_PATH
exec "${LEAN:-lean}" -j1  "${1:-Adaptive.lean}"
