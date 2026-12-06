#!/usr/bin/env bash
# The two synthetic twins (scripts/gen_rewrite.py): bun-edit-rw and git-log-rw,
# same files as the real corpus, about 80 % of the lines changed with the
# corpus's own kind of edits. Then git's minimal counts (.ref) and the stats.
# Run from cuda/ on a compute node: srun -p class2 -c 8 bash scripts/make_synth.sh
set -euo pipefail
cd "$(dirname "$0")/.."
DATA=${DATA:-$HOME/gd-cuda-data}
mkdir -p "$DATA/synth"
make build/oracle > /dev/null
for c in bun-edit git-log; do
  python3 -I scripts/gen_rewrite.py "$DATA/real/$c/min.cases" "$DATA/synth/$c-rw.cases" 0.8 1
  build/oracle "$DATA/synth/$c-rw.cases" > "$DATA/synth/$c-rw.cases.ref"
done
python3 -I scripts/stats.py "$DATA"/real/*/min.cases "$DATA"/synth/*.cases
