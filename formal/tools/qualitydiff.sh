#!/bin/sh
# Exact checks of tobj_tess's SHAPE and QUAD output (formal/QualityCheck.lean)
# on random integer faces in z = 0: valid triangles, every internal edge
# locally Delaunay, and for QUAD documented convex pairs whose count is the
# maximum matching of the dual tree (Obj.TessTreeMatch's recurrence).
#
# Usage: formal/tools/qualitydiff.sh [count]
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$here/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/qualitydiff.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

(cd "$here" && lake build qualitycheck >/dev/null)
${CC:-cc} -std=c11 -O1 -I"$root/src" -o "$tmp/quality_dump" "$root/tests/quality_dump.c" "$root/src/tobj_tess.c" -lm
"$tmp/quality_dump" gen "${1:-3000}" >"$tmp/in"
for q in shape quad; do
  "$tmp/quality_dump" $q <"$tmp/in" >"$tmp/out"
  "$here/.lake/build/bin/qualitycheck" $q <"$tmp/out" >"$tmp/res"
  bad=$(grep -vc '^ok$' "$tmp/res" || true)
  if [ "$bad" != 0 ]; then
    paste -d '#' "$tmp/res" "$tmp/out" | grep -v '^ok#' | head -3 | cut -c1-300 >&2
    echo "qualitydiff: $q: $bad failures" >&2
    exit 1
  fi
done
for q in shape quad; do
  printf '%s\n' \
    '4 0 0 1 0 1 1 0 1 | 0 | 0 1 2;0 1 2 | 0 0' \
    '4 0 0 1 0 1 1 0 1 | 0 | 0 1 2;4 2 3 | 0 0' \
    '4 0 0 1 0 1 1 0 1 | 0 | 0 1 2;0 1 3 | 0 0' \
    | "$here/.lake/build/bin/qualitycheck" "$q" >"$tmp/bad"
  if grep -q '^ok$' "$tmp/bad"; then
    echo "qualitydiff: accepted invalid $q geometry" >&2
    exit 1
  fi
done
n=$(wc -l <"$tmp/in")
echo "qualitydiff: $n faces, SHAPE Delaunay and QUAD maximum matching hold"
