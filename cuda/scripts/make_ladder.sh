#!/usr/bin/env bash
# The controlled grid (scripts/gen_ladder.py): 9 file lengths x 7 shares of
# changed lines, K = 200 pairs per cell, all from the old files of git's
# history (real/git-log) and its own hunks; then git's minimal counts (.ref)
# and the stats. The counts come from build/xdiff (git's xdiffi.c, every pair
# in parallel): the sum of the changed lines of its edit script, checked
# first against build/oracle on an input that has both.
# Run from cuda/ on a compute node: sbatch scripts/make_ladder.sbatch
set -euo pipefail
cd "$(dirname "$0")/.."
DATA=${DATA:-$HOME/gd-cuda-data}
L=$DATA/ladder
make build/oracle > /dev/null
gcc -std=c11 -O2 -fopenmp -w -I ../fuzz ../gpu/core.c -o build/xdiff
export OMP_NUM_THREADS=${SLURM_CPUS_PER_TASK:-16}
counts() {  # counts CASES: git's minimal count of every pair, from xdiff's edit script
  build/xdiff "$1" 2> /dev/null | awk 'r == 0 { r = $1; s = 0; if (r == 0) print 0; next }
                                       { s += $3 + $4; r--; if (r == 0) print s }'
}
for f in "$DATA"/grid/bins/size-t80-1000.cases "$DATA"/test/fuzz-edit-1.cases; do
  [[ -s $f.ref ]] || build/oracle "$f" > "$f.ref"
  counts "$f" | cmp - "$f.ref" || { echo "xdiff counts differ from the oracle on $f"; exit 1; }
  echo "xdiff counts = oracle on $(basename "$f")"
done
python3 -I scripts/gen_ladder.py "$DATA/real/git-log/min.cases" "$L" 200 1 \
  100,200,400,800,1600,3200,6400,12800,25600 1,2,5,10,20,40,80
for f in "$L"/*.cases; do counts "$f" > "$f.ref"; done
python3 -I scripts/stats.py "$L"/*.cases
