#!/bin/sh
# Differential check: tobj_orient_sign (tobj_tess.c) vs the exact Int oracle
# `orientsign` (formal/OrientSignProbe.lean, built on Obj.TessEar.orient) over
# random, near-collinear (ulp-perturbed) and exactly collinear inputs whose
# coordinates lie in the range where the C claims exactness.
#
# Usage: formal/tools/orientdiff.sh
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$here/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/orientdiff.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

(cd "$here" && lake build orientsign >/dev/null)
${CC:-cc} -std=c11 -O1 -I"$root/src" -o "$tmp/orient_dump" "$root/tests/orient_dump.c" -lm
"$tmp/orient_dump" >"$tmp/in"
"$tmp/orient_dump" sign <"$tmp/in" >"$tmp/c"
"$here/.lake/build/bin/orientsign" <"$tmp/in" >"$tmp/lean"
n=$(wc -l <"$tmp/in")
zeros=$(grep -c '^0$' "$tmp/lean" || true)
if ! cmp -s "$tmp/c" "$tmp/lean"; then
  paste "$tmp/in" "$tmp/c" "$tmp/lean" | awk '$7 != $8' | head -5 >&2
  echo "orientdiff: MISMATCH" >&2
  exit 1
fi
echo "orientdiff: $n vectors match ($zeros exactly collinear)"
