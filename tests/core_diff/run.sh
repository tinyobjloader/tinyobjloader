#!/bin/sh
# Differential check: verified-core loader vs legacy dispatcher, full scene.
# Usage: tests/core_diff/run.sh [file.obj ...]   (default: models/*.obj + tests/*.obj)
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
tmp=${TMPDIR:-/tmp}/core_diff.$$
mkdir -p "$tmp"
trap 'rm -rf "$tmp"' EXIT
CC=${CC:-cc}
for v in core legacy; do
  def=""; [ "$v" = legacy ] && def="-DTOBJ_FORCE_LEGACY"
  $CC -std=c11 -O1 -I"$root/src" $def "$root/tests/core_diff/scene_dump.c" \
     "$root/src/tiny_obj_c.c" "$root/src/tobj_tess.c" -lm -o "$tmp/dump_$v"
done
[ $# -gt 0 ] || set -- "$root"/models/*.obj "$root"/tests/*.obj
pass=0; fail=0
for f in "$@"; do
  "$tmp/dump_core" "$f" >"$tmp/a.txt" 2>&1 || true
  "$tmp/dump_legacy" "$f" >"$tmp/b.txt" 2>&1 || true
  if cmp -s "$tmp/a.txt" "$tmp/b.txt"; then pass=$((pass+1))
  else fail=$((fail+1)); echo "DIFF: $f"; diff "$tmp/b.txt" "$tmp/a.txt" | head -8; fi
done
echo "core_diff: $pass match, $fail differ"
[ "$fail" -eq 0 ]
