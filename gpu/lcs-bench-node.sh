#!/usr/bin/env bash
# Gate and timing of one GPU LCS binary: five runs of each input, each
# compared with the minimal reference counts.
set -uo pipefail
cd "$(dirname "$0")/.."
[[ ${SLURM_JOB_NODELIST:-} == a06 ]] || { echo 'GPU runs require a06 in Slurm'; exit 2; }
bin=${1:?binary} tag=${2:?tag}
data=${DATA:-$HOME/gd-data}
out=build/lcs-results
mkdir -p "$out"
raw=$out/gpu-raw-$tag.tsv info=$out/gpu-info-$tag.txt
: > "$raw"
nvidia-smi --query-gpu=name,pcie.link.gen.current,pcie.link.width.current,clocks.sm --format=csv > "$info"
for c in bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min fuzz/all; do
 for r in 1 2 3 4 5; do
  timeout 180 "$bin" "$data/$c.cases" > "$out/gpu-$tag.txt" 2> "$out/gpu-$tag.err" || { cat "$out/gpu-$tag.err"; echo "$tag FAIL run $c"; exit 1; }
  cmp "$out/gpu-$tag.txt" "$data/$c.lcs-ref" || { echo "$tag FAIL gate $c"; exit 1; }
  awk -v c="$c" -v r="$r" '/^ms /{print c,r,$2,$4,$6,$8,$10}' "$out/gpu-$tag.err" >> "$raw"
 done
 echo "$c $(grep -v '^ms ' "$out/gpu-$tag.err" | tr '\n' ' ')" >> "$info"
done
echo "$tag GPU gate PASS"
