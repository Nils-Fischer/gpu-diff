#!/usr/bin/env bash
# Compile on cds2 login; run only in Slurm on a06. No local GPU execution.
# Usage: bash gpu/lcs-cds2.sh prep | trace | "attempt note" [--baseline]
#   prep: time the C references on 64 CPUs and refresh gpu/lcs-cpu*-a06.tsv.
#   trace: print the time of each phase of gpu/lcs.mojo.
#   note: gate and time gpu/lcs.mojo, then add a row to gpu/lcs-log-cds2.tsv.
set -euo pipefail
cd "$(dirname "$0")/.."
. gpu/cds2-lib.sh
mkdir -p build/lcs-results
rsh "mkdir -p $rdir/gpu $rdir/build $rdir/fuzz/vendor"
rsync -az gpu/lcs*.mojo gpu/lcs*.c gpu/lcs*.h gpu/lcs*.sh "$host:$rdir/gpu/"
rsync -az fuzz/oracle.c fuzz/xinclude.h "$host:$rdir/fuzz/"
rsync -az fuzz/vendor/xdiffi.c fuzz/vendor/xdiff.h "$host:$rdir/fuzz/vendor/"
rsh 'cd gd-mojo && gcc -std=c11 -O2 -I fuzz gpu/lcs-oracle.c -o build/lcs-oracle'
rsh 'test -z "$(squeue -h -u "$USER")"' || { echo 'Finish the active job first'; exit 1; }
if [[ ${1:-} == prep ]]; then
 JOB_CPUS=64 job gd-lcs-cpu 30 'gcc -std=c11 -O3 -march=native -fopenmp gpu/lcs-cpu.c -o build/lcs-cpu && bash gpu/lcs-prep-node.sh' > build/lcs-prep.out 2> build/lcs-prep.err
 rsync -az "$host:$rdir/build/lcs-results/" build/lcs-results/
 for kind in cpu cpu-all default; do command cp "build/lcs-results/$kind.tsv" "gpu/lcs-$kind-a06.tsv"; done
else
 note=${1:?pass prep, trace or an attempt note}
 rsh 'cd gd-mojo && gcc -std=c11 -O3 -fPIC -c gpu/lcs-bridge.c -o build/lcs-bridge.o && ~/mojo-smoke/.venv/bin/mojo build --target-accelerator nvidia:sm_75 gpu/lcs.mojo -Xlinker build/lcs-bridge.o -o build/lcs_gpu' > build/lcs-build.txt 2>&1
 if [[ $note == trace ]]; then # per-phase times, each phase with its own wait
  job gd-lcs-trace 10 'test "$SLURM_JOB_NODELIST" = a06 && for c in bun-edit/def bun-port/def git-log/def fuzz/all; do for r in 1 2; do echo "== $c"; LCS_TRACE=1 build/lcs_gpu $HOME/gd-data/$c.cases 2>&1 | grep -v "^[0-9]*$"; done; done' | tee build/lcs-trace.out
  exit
 fi
 job gd-lcs-gpu 30 'bash gpu/lcs-bench-node.sh build/lcs_gpu' > build/lcs-gpu.out 2> build/lcs-gpu.err
 rsync -az "$host:$rdir/build/lcs-results/gpu-raw.tsv" "$host:$rdir/build/lcs-results/gpu-info.txt" build/lcs-results/
 UV_CACHE_DIR=build/uv-cache uv run python gpu/lcs-analyze.py build/lcs-results/gpu-raw.tsv "$note" ${2:-}
fi
