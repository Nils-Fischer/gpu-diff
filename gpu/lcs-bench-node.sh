#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
bin=${1:-build/lcs_mojo}
data=${DATA:-$HOME/gd-data}
out=build/lcs-results
mkdir -p "$out"
: > "$out/gpu-raw.tsv"
for c in fuzz/all bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min; do
 for r in 1 2 3 4 5; do
  timeout 180 "$bin" "$data/$c.cases" > "$out/gpu.txt" 2> "$out/gpu.err"
  cmp "$out/gpu.txt" "$data/$c.lcs-ref"
  awk -v c="$c" -v r="$r" '/^ms /{print c,r,$2,$4,$6,$8,$10}' "$out/gpu.err" | tee -a "$out/gpu-raw.tsv"
 done
done
echo 'GPU gate PASS'
