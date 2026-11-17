#!/usr/bin/env bash
# Gate and timing of the GPU LCS: five runs of each input, each compared with
# the minimal reference counts.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ ${SLURM_JOB_NODELIST:-} == a06 ]] || { echo 'GPU runs require a06 in Slurm'; exit 2; }
bin=${1:-build/lcs_gpu}
data=${DATA:-$HOME/gd-data}
out=build/lcs-results
mkdir -p "$out"
: > "$out/gpu-raw.tsv"
: > "$out/gpu-info.txt"
for c in bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min fuzz/all; do
 for r in 1 2 3 4 5; do
  timeout 180 "$bin" "$data/$c.cases" > "$out/gpu.txt" 2> "$out/gpu.err" || { cat "$out/gpu.err"; echo "FAIL run $c"; exit 1; }
  cmp "$out/gpu.txt" "$data/$c.lcs-ref"
  awk -v c="$c" -v r="$r" '/^ms /{print c,r,$2,$4,$6,$8,$10}' "$out/gpu.err" | tee -a "$out/gpu-raw.tsv"
 done
 echo "$c $(grep -v '^ms ' "$out/gpu.err" | tr '\n' ' ')" | tee -a "$out/gpu-info.txt"
done
echo 'GPU gate PASS'
