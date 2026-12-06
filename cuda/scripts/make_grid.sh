#!/usr/bin/env bash
# The inputs of the curves, all from git's repository (real/git-log):
#   grid/full/tPP     every old file, rewritten with git's own hunks so that
#                     about PP % of the lines change (PP = 1 ... 80)
#   grid/small-tPP    its pairs whose old file has <= 2,000 lines
#   grid/large-tPP    the others (the same split as quad/)
#   grid/size-tPP-B   155 pairs whose old file length is in bin B, for PP = 1
#                     and 80 (the same pairs for both)
# then git's minimal counts (.ref) and the stats.
# Run from cuda/ on a compute node: sbatch scripts/make_grid.sbatch
set -euo pipefail
cd "$(dirname "$0")/.."
DATA=${DATA:-$HOME/gd-cuda-data}
G=$DATA/grid
mkdir -p "$G/full"
make build/oracle > /dev/null
python3 -I scripts/gen_grid.py "$DATA/real/git-log/min.cases" "$G/full" 1 1 2 5 10 20 35 50 65 80
ls "$G"/full/t*.cases | xargs -P 9 -I{} sh -c 'build/oracle {} > {}.ref'
cmp "$G/full/t80.cases" "$DATA/synth/git-log-rw.cases" && echo "grid t80 is synth/git-log-rw (the quad's many)"
for f in "$G"/full/t*.cases; do
  t=$(basename "$f" .cases)
  python3 -I scripts/split_len.py "$f" 2000 "$G/small-$t.cases" "$G/large-$t.cases"
done
python3 -I scripts/size_bins.py 155 7 "$G" "$G/full/t01.cases" "$G/full/t80.cases"
python3 -I scripts/stats.py "$G"/*.cases
