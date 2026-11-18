#!/usr/bin/env bash
# Compile on cds2 login; run only in Slurm on a06. No local GPU execution.
# Usage: bash gpu/lcs-cds2.sh prep
#          time the C references on 64 CPUs; refresh gpu/lcs-cpu*-a06.tsv.
#        bash gpu/lcs-cds2.sh bench tag=file.mojo ...
#          build each variant; one job gates and times them all;
#          results in build/lcs-results/gpu-raw-<tag>.tsv. A tag ending in -cold
#          runs with LCS_COLD=1 (no PCIe warm-up).
#        bash gpu/lcs-cds2.sh collect jobid tag ...   (fetch a job whose poller stopped)
#        bash gpu/lcs-cds2.sh log tag "note" [--baseline]   (add a row to gpu/lcs-log-cds2.tsv)
#        bash gpu/lcs-cds2.sh trace file.mojo   (time of each phase)
set -euo pipefail
cd "$(dirname "$0")/.."
. gpu/cds2-lib.sh
mkdir -p build/lcs-results
fetch() { for tag in "$@"; do rsy -az "$host:$rdir/build/lcs-results/gpu-raw-$tag.tsv" "$host:$rdir/build/lcs-results/gpu-info-$tag.txt" build/lcs-results/ || true; done; }
case ${1:?} in
log) UV_CACHE_DIR=build/uv-cache uv run python gpu/lcs-analyze.py "build/lcs-results/gpu-raw-$2.tsv" "$3" --rev "$2" ${4:-}; exit;;
collect) id=$2; shift 2; collect "$id" > build/lcs-gpu.out 2> build/lcs-gpu.err || true; tail -3 build/lcs-gpu.out; fetch "$@"; exit;;
esac
rsh "mkdir -p $rdir/gpu $rdir/build $rdir/fuzz/vendor"
rsy -az gpu/lcs*.mojo gpu/lcs*.c gpu/lcs*.h gpu/lcs*.sh "$host:$rdir/gpu/"
rsy -az fuzz/oracle.c fuzz/xinclude.h "$host:$rdir/fuzz/"
rsy -az fuzz/vendor/xdiffi.c fuzz/vendor/xdiff.h "$host:$rdir/fuzz/vendor/"
rsh 'cd gd-mojo && gcc -std=c11 -O2 -I fuzz gpu/lcs-oracle.c -o build/lcs-oracle'
rsh 'test -z "$(squeue -h -u "$USER")"' || { echo 'Finish the active job first'; exit 1; }
build() { # tag file
 rsh "cd gd-mojo && gcc -std=c11 -O3 -fPIC -c gpu/lcs-bridge.c -o build/lcs-bridge.o && ~/mojo-smoke/.venv/bin/mojo build --target-accelerator nvidia:sm_75 gpu/$(basename "$2") -Xlinker build/lcs-bridge.o -o build/lcs_$1" > "build/lcs-build-$1.txt" 2>&1 || { tail -30 "build/lcs-build-$1.txt"; exit 1; }
}
case $1 in
prep)
 JOB_CPUS=64 job gd-lcs-cpu 30 'gcc -std=c11 -O3 -march=native -fopenmp gpu/lcs-cpu.c -o build/lcs-cpu && bash gpu/lcs-prep-node.sh' > build/lcs-prep.out 2> build/lcs-prep.err
 rsy -az "$host:$rdir/build/lcs-results/" build/lcs-results/
 for kind in cpu cpu-all default; do command cp "build/lcs-results/$kind.tsv" "gpu/lcs-$kind-a06.tsv"; done;;
trace)
 build trace "$2"
 rsy -az build/probe "$host:$rdir/build/"
 job gd-lcs-trace 15 'bash gpu/lcs-trace-node.sh build/lcs_trace' > build/lcs-trace.out 2>&1 || true;;
bench)
 shift; tags=(); cmd='test "$SLURM_JOB_NODELIST" = a06'
 for v in "$@"; do tag=${v%%=*}; build "$tag" "${v#*=}"; tags+=("$tag"); env=; [[ $tag == *-cold ]] && env="LCS_COLD=1 "; cmd+="; ${env}bash gpu/lcs-bench-node.sh build/lcs_$tag $tag"; done
 # TRACE=tag: also print the phase times and probes of that variant.
 if [[ -n ${TRACE:-} ]]; then rsy -az build/probe "$host:$rdir/build/"; cmd+="; echo TRACE; bash gpu/lcs-trace-node.sh build/lcs_$TRACE"; fi
 job gd-lcs-gpu 30 "$cmd" > build/lcs-gpu.out 2> build/lcs-gpu.err || true
 grep -E 'PASS|FAIL|differ' build/lcs-gpu.out || true
 command sed -n '/^TRACE$/,$p' build/lcs-gpu.out > build/lcs-trace.out
 fetch "${tags[@]}";;
esac
