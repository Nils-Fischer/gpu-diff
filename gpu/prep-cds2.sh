#!/usr/bin/env bash
# One-time setup for gpu/climb-cds2.sh. Run it on this Mac. It copies gpu/
# and fuzz/ to cds2:~/gd-mojo and the fuzz set to cds2:~/gd-data/fuzz, builds
# build/core_fair and build/oracle there (gcc -O2, as bench/build.sh), and
# runs gpu/prep-node.sh in one exclusive Slurm job on a06. It copies the
# baseline back to gpu/core-a06.tsv and checks that the references equal
# this Mac's (~/gd-data/*.ref).
set -euo pipefail
cd "$(dirname "$0")/.."
data=${DATA:-$HOME/gd-data}
. gpu/cds2-lib.sh
rsh "mkdir -p $rdir/build gd-data/fuzz"
rsync -a --exclude '*.tsv' gpu fuzz "$host:$rdir/"
rsync -az --ignore-existing "$data/fuzz/all.cases" "$host:gd-data/fuzz/all.cases"
rsh "cd $rdir && gcc -std=c11 -O2 -fopenmp -w -I fuzz gpu/core.c -o build/core_fair &&
  gcc -std=c11 -O2 -w -I fuzz fuzz/oracle.c -o build/oracle"
job gd-prep 30 "bash gpu/prep-node.sh"
rsync -a "$host:gd-data/core-a06.tsv" gpu/core-a06.tsv
for cm in bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min fuzz/all; do
  [[ $(rsh "md5sum < gd-data/$cm.ref" | cut -d' ' -f1) == $(md5 -q "$data/$cm.ref") ]] ||
    { echo "reference differs from this Mac's on $cm"; exit 1; }
done
echo "references equal this Mac's"
