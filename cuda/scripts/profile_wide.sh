#!/usr/bin/env bash
# GPU time per kernel on the inputs where one warp per pair limits the GPU
# (wide rounds, few large pairs), for both GPU versions (nsys, timed part
# only): the per-name sum, then every launch of the wide round (stream 0,
# after the first pass). Run from cuda/: sbatch scripts/profile_wide.sbatch
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=$PATH:/usr/local/cuda/bin
DATA=${DATA:-$HOME/gd-cuda-data}
make all > /dev/null || exit 1
tmp=$(mktemp -d -p "$PWD/results")
export TMPDIR=$tmp
trap 'rm -rf "$tmp"' EXIT
for f in real/bun-port/min real/git-log/min sweep/density-50 sweep/size-50000; do
  for mode in "" --myers; do
    echo "== $f $mode"
    nsys profile --capture-range=cudaProfilerApi -o "$tmp/p" --force-overwrite true \
      build/gpudiff $mode "$DATA/$f.cases" > /dev/null 2> "$tmp/err" || { echo "nsys failed"; tail -3 "$tmp/err"; }
    grep gpudiff: "$tmp/err"
    nsys stats --report cuda_gpu_kern_sum --force-export true "$tmp/p.nsys-rep" > "$tmp/sum.txt" 2>&1
    grep -E 'Time \(%\)|k_' "$tmp/sum.txt" | cut -c1-160 || tail -5 "$tmp/sum.txt"
    if [[ -z $mode ]]; then
      echo "-- launches on stream 0 after the first pass (wide round):"
      nsys stats --report cuda_gpu_trace --format csv --force-export true "$tmp/p.nsys-rep" > "$tmp/tr.csv" 2>&1
      python3 -I scripts/wide_launches.py "$tmp/tr.csv"
    fi
  done
done
true
