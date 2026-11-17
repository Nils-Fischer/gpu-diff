#!/usr/bin/env bash
# Build the step-latency probe on the cds2 login node; run it in Slurm on a06.
set -euo pipefail
cd "$(dirname "$0")/.."
. gpu/cds2-lib.sh
rsh "mkdir -p $rdir/gpu $rdir/build"
rsync -az gpu/lcs-probe.mojo "$host:$rdir/gpu/"
rsh 'test -z "$(squeue -h -u "$USER")"' || { echo 'Finish the active job first'; exit 1; }
rsh 'cd gd-mojo && ~/mojo-smoke/.venv/bin/mojo build --target-accelerator nvidia:sm_75 gpu/lcs-probe.mojo -o build/lcs_probe' > build/lcs-probe-build.txt 2>&1
job gd-lcs-probe 10 'test "$SLURM_JOB_NODELIST" = a06 && build/lcs_probe 200000' | tee gpu/lcs-probe-a06.tsv
