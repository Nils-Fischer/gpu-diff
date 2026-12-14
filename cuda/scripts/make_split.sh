#!/usr/bin/env bash
# Each of the 4 corpora of the slides, split by file length (scripts/split_len.py):
# pairs whose longer file has at most 2,000 lines, and the others.
# Run from cuda/ on a compute node: srun -p class2 -c 2 bash scripts/make_split.sh
set -euo pipefail
cd "$(dirname "$0")/.."
DATA=${DATA:-$HOME/gd-cuda-data}
S=$DATA/split
mkdir -p "$S"
for src in real/bun-edit/min:bun-edit real/git-log/min:git-log synth/bun-edit-rw:bun-edit-rw synth/git-log-rw:git-log-rw; do
  f=${src%%:*}; n=${src#*:}
  python3 -I scripts/split_len.py "$DATA/$f.cases" 2000 "$S/$n-short.cases" "$S/$n-long.cases"
done
python3 -I scripts/stats.py "$S"/*.cases
