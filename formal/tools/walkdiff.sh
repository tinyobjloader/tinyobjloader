#!/bin/sh
# Differential check: the ear-clipping path of tobj_tess (tobj_tess_run2d,
# NO_DP; z-order index and blocker cache from 64 corners) vs `walkdiff`
# (formal/WalkDiff.lean: the proved control loop Obj.TessWalk.go driven by
# exact Int transcriptions of the C ear and convexity tests).
#
# Usage: formal/tools/walkdiff.sh [count]
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$here/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/walkdiff.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

(cd "$here" && lake build walkdiff >/dev/null)
${CC:-cc} -std=c11 -O1 -I"$root/src" -o "$tmp/walk_dump" "$root/tests/walk_dump.c" "$root/src/tobj_tess.c" -lm
"$tmp/walk_dump" gen "${1:-20000}" >"$tmp/in"
"$tmp/walk_dump" <"$tmp/in" >"$tmp/c"
"$here/.lake/build/bin/walkdiff" <"$tmp/in" >"$tmp/lean"
n=$(wc -l <"$tmp/in")
big=$(awk '$1 >= 64' "$tmp/in" | wc -l)
if ! cmp -s "$tmp/c" "$tmp/lean"; then
  paste -d '|' "$tmp/in" "$tmp/c" "$tmp/lean" | awk -F'|' '$2 != $3' | head -3 >&2
  echo "walkdiff: MISMATCH" >&2
  exit 1
fi
echo "walkdiff: $n faces match ($big with the z-order index)"
