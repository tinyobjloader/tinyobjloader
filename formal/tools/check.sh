#!/bin/sh
# Build the Lean formalization under a hard memory cap and reject proof-stack
# regressions that caused the old OOMs.
set -eu

cd "$(dirname "$0")/.."
export PATH="${HOME}/.elan/bin:${PATH}"
export LEAN_NUM_THREADS=1

systemd-run --user --scope \
  -p MemoryMax=4G -p MemorySwapMax=0 \
  sh -c 'lake build && lake build objdiff'

python3 tools/c2flat.py --check

# Exact orientation sign: tobj_orient_sign vs the Int oracle on Obj.TessEar.orient.
sh tools/orientdiff.sh
sh tools/dpdiff.sh 4000
sh tools/walkdiff.sh 5000
sh tools/incircdiff.sh
sh tools/qualitydiff.sh 1500
sh tools/balancediff.sh


if grep -R -n -w -E 'sorry|admit' Obj --include='*.lean'; then
  echo "forbidden placeholder found" >&2
  exit 1
fi

if grep -R -n -E 'mc_simp|maxHeartbeats|maxRecDepth|native_decide|bv_decide' \
    Obj --include='*.lean'; then
  echo "forbidden old proof-stack workaround found" >&2
  exit 1
fi

if grep -R -n -E 'simp \[Gen|unfold Gen|simpa \[Gen' Obj --include='*.lean'; then
  echo "generated-AST unfolding found" >&2
  exit 1
fi

echo "formal checks passed"
