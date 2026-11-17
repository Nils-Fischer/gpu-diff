#!/usr/bin/env bash
# Fair full-table and exact-band CPU baselines; build with -march=native here.
set -euo pipefail
cd "$(dirname "$0")/.."
data=${DATA:-$HOME/gd-data}
out=build/lcs-results
mkdir -p "$out"
: > "$out/cpu-all.tsv"
: > "$out/cpu.tsv"
: > "$out/cpu-full.tsv"
: > "$out/cpu-band.tsv"
lscpu > "$out/lscpu.txt"
printf '%s\n' "$SLURM_JOB_ID $SLURM_CPUS_PER_TASK $SLURM_JOB_NODELIST" > "$out/cpu-job.txt"
for c in bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min fuzz/all; do
 [[ -s $data/$c.lcs-ref ]] || build/lcs-oracle "$data/$c.cases" > "$data/$c.lcs-ref"
 for mode in dense hybrid band; do
  if [[ $mode == band ]];then band=1;mask=hybrid;else band=0;mask=$mode;fi
  for nt in 8 16 32 64; do
   for r in 1 2 3 4 5; do
    OMP_NUM_THREADS=$nt LCS_MASK_MODE=$mask LCS_BAND=$band build/lcs-cpu "$data/$c.cases" > "$out/cpu.txt" 2> "$out/cpu.err"
    cmp "$out/cpu.txt" "$data/$c.lcs-ref"
    awk '/^ms /{print $2}' "$out/cpu.err"
   done > "$out/times.txt"
   med=$(sort -n "$out/times.txt" | awk 'NR==3')
   printf '%s\t%s\t%s\t%s\n' "$c" "$med" "$nt" "$mode" | tee -a "$out/cpu-all.tsv"
  done
 done
 awk -v c="$c" '$1==c' "$out/cpu-all.tsv" | sort -k2,2n | head -1 >> "$out/cpu.tsv"
 awk -v c="$c" '$1==c&&$4!="band"' "$out/cpu-all.tsv" | sort -k2,2n | head -1 >> "$out/cpu-full.tsv"
 awk -v c="$c" '$1==c&&$4=="band"' "$out/cpu-all.tsv" | sort -k2,2n | head -1 >> "$out/cpu-band.tsv"
done
OMP_NUM_THREADS=64 build/lcs-cpu "$data/fuzz/all.cases" plain > "$out/plain.txt" 2> "$out/plain.err"
cmp "$out/plain.txt" "$data/fuzz/all.lcs-ref"
echo 'plain fuzz gate PASS'
