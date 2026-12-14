#!/bin/sh
# Differential check: the DP path of tobj_tess (tobj_tess_impl.inc) vs the
# Lean transcription `dpdiff` (formal/DPDiff.lean, exact Int predicates; its
# table loop is proved equal to Obj.TessDP.dpL in Obj/TessDPExec.lean) on
# random star-shaped integer faces of 5..16 corners.
#
# Usage: formal/tools/dpdiff.sh [count]
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$here/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/dpdiff.XXXXXX")
trap 'rm -rf "$tmp"' EXIT

(cd "$here" && lake build dpdiff >/dev/null)
${CC:-cc} -std=c11 -O1 -I"$root/src" -o "$tmp/dp_dump" "$root/tests/dp_dump.c" "$root/src/tobj_tess.c" -lm
"$tmp/dp_dump" gen "${1:-20000}" >"$tmp/in"
"$tmp/dp_dump" <"$tmp/in" >"$tmp/c"
"$here/.lake/build/bin/dpdiff" <"$tmp/in" >"$tmp/lean"
paste -d '|' "$tmp/in" "$tmp/c" "$tmp/lean" | awk -F'|' '
  $3 == "SKIP" { skip++; next }
  $3 == "NONE" { none++; next }
  $2 != $3 { bad++; if (bad <= 5) print > "/dev/stderr"; next }
  { ok++ }
  END { printf "dpdiff: %d DP faces match, %d skipped (fan/ear), %d infeasible, %d mismatches\n", ok, skip, none, bad; exit bad > 0 }'
