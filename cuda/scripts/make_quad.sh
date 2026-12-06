#!/usr/bin/env bash
# The four inputs of the slides, all from git's repository (git-log) and its
# rewrite (git-log-rw), split by the length of the old file (<= 2,000 lines or
# more): small-few, small-many, large-few, large-many.
# Run from cuda/ on a compute node: srun -p class2 -c 2 bash scripts/make_quad.sh
set -euo pipefail
cd "$(dirname "$0")/.."
DATA=${DATA:-$HOME/gd-cuda-data}
Q=$DATA/quad
mkdir -p "$Q"
python3 -I scripts/split_len.py "$DATA/real/git-log/min.cases" 2000 "$Q/small-few.cases" "$Q/large-few.cases"
python3 -I scripts/split_len.py "$DATA/synth/git-log-rw.cases" 2000 "$Q/small-many.cases" "$Q/large-many.cases"
python3 -I scripts/stats.py "$Q"/*.cases
