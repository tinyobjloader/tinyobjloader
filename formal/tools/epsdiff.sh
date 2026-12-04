#!/bin/sh
# Differential check (GAP 7): the hand-written ear-loop `epsScaleFunc`
# (formal/Obj/C0/EarMemStep.lean) vs the C expression in tobj_tess.c:
#
#   double eps_scaled = eps_a * (relax == 0 ? 1.0 : (relax == 1 ? 1e3 : 1e12));
#
# formal/EpsScaleDump.lean runs the actual FlatC function through the
# executable interpreter (Obj/CExec.lean) over a fixed sweep of (eps_bits,
# relax) inputs; tests/eps_scale_dump.c prints the same from C. This script
# builds both and diffs them.
#
# Usage: formal/tools/epsdiff.sh
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$here/.." && pwd)
tmp=${TMPDIR:-/tmp}/epsdiff.$$
mkdir -p "$tmp"
trap 'rm -rf "$tmp"' EXIT

(cd "$here" && lake build epsdiff >/dev/null)
cc -std=c11 -O1 -I"$root" "$root/tests/eps_scale_dump.c" -lm -o "$tmp/eps_c"

"$here/.lake/build/bin/epsdiff" >"$tmp/lean.txt"
awk '{print $1, $2}' "$tmp/lean.txt" | "$tmp/eps_c" >"$tmp/c.txt"

if cmp -s "$tmp/lean.txt" "$tmp/c.txt"; then
  echo "epsdiff: $(wc -l <"$tmp/lean.txt" | tr -d ' ') vectors match"
else
  echo "epsdiff: DIFF (epsScaleFunc vs C eps_scaled)"
  diff "$tmp/c.txt" "$tmp/lean.txt" | head -20
  exit 1
fi
