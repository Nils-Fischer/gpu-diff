#!/usr/bin/env bash
# Batch size: the first 1, 10 and 50 pairs of some cells of the grid, timed
# with the full 200 in the same job (scripts/final.sh, git on one thread too).
# Also: where the real pairs of git's history fall on the grid.
set -uo pipefail
cd "$(dirname "$0")/.."
DATA=${DATA:-$HOME/gd-cuda-data}
python3 -I scripts/real_cells.py "$DATA/real/git-log/min.cases"
CELLS=()
for L in 00100 00400 01600 06400 25600; do
  for p in 01 20; do CELLS+=("$DATA/ladder/L$L-t$p.cases"); done
done
for k in 1 10 50; do python3 -I scripts/batch_cut.py "$DATA/batch" $k "${CELLS[@]}"; done
for f in "${CELLS[@]}"; do
  b=$(basename "$f" .cases)
  cp "$f" "$DATA/batch/$b-k200.cases"; cp "$f.ref" "$DATA/batch/$b-k200.cases.ref"
done
ONLY="ladder/L00100-t10.cases batch/*.cases" bash scripts/final.sh
