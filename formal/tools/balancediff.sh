#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/balancediff.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
${CC:-cc} -std=c11 -O1 "$here/../tests/balance_dump.c" -lm -o "$tmp/dump"
"$tmp/dump" >"$tmp/c"
(cd "$here" && lake build Obj.TessBalance >/dev/null && lake env lean --run BalanceProbe.lean) >"$tmp/lean"
diff -u "$tmp/c" "$tmp/lean"
echo "balancediff: 156 C and Lean seeds match"
