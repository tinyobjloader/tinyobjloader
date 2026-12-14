#!/bin/sh
# Differential check: tobj_incircle_sign (tobj_tess.c) vs the exact Int oracle
# `incircsign` (formal/IncircSignProbe.lean, exact Int determinant) over
# random, near-cocircular (ulp-perturbed) and exactly cocircular inputs whose
# coordinates lie in the range where the C claims exactness.
#
# Usage: formal/tools/incircdiff.sh
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$here/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/incircdiff.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

(cd "$here" && lake build incircsign >/dev/null)
${CC:-cc} -std=c11 -O1 -I"$root/src" -o "$tmp/incirc_dump" "$root/tests/incirc_dump.c" -lm
"$tmp/incirc_dump" >"$tmp/in"
"$tmp/incirc_dump" sign <"$tmp/in" >"$tmp/c"
"$here/.lake/build/bin/incircsign" <"$tmp/in" >"$tmp/lean"
n=$(wc -l <"$tmp/in")
zeros=$(grep -c '^0$' "$tmp/lean" || true)
if ! cmp -s "$tmp/c" "$tmp/lean"; then
  paste "$tmp/in" "$tmp/c" "$tmp/lean" | awk '$9 != $10' | head -5 >&2
  echo "incircdiff: MISMATCH" >&2
  exit 1
fi
echo "incircdiff: $n vectors match ($zeros exactly cocircular)"
