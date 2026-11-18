#!/usr/bin/env bash
# CPU baselines: full table, certified band, and reduced input with a band.
# Build with -march=native here.
set -euo pipefail
cd "$(dirname "$0")/.."
data=${DATA:-$HOME/gd-data}
out=build/lcs-results
[[ ${SLURM_JOB_NODELIST:-} == a06 && ${SLURM_CPUS_PER_TASK:-0} == 64 ]] || { echo 'Need a06 and 64 CPUs in Slurm'; exit 2; }
mkdir -p "$out"
: > "$out/cpu-all.tsv"
: > "$out/cpu.tsv"
: > "$out/default.tsv"
lscpu > "$out/lscpu.txt"
printf '%s\n' "$SLURM_JOB_ID $SLURM_CPUS_PER_TASK $SLURM_JOB_NODELIST" > "$out/cpu-job.txt"
for c in bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min fuzz/all; do
 [[ -s $data/$c.lcs-ref ]] || build/lcs-oracle "$data/$c.cases" > "$data/$c.lcs-ref"
 build/lcs-oracle "$data/$c.cases" default > "$out/default.txt"
 paste "$out/default.txt" "$data/$c.lcs-ref" | awk -v c="$c" '$1>$2 {n++;extra+=$1-$2} END{print c,NR,n+0,extra+0}' >> "$out/default.tsv"
 for mode in hybrid band reduce; do  # dense: never the best on a06
  reduce=0;band=0;mask=$mode
  if [[ $mode == band ]];then band=1;mask=hybrid;fi
  if [[ $mode == reduce ]];then reduce=1;mask=hybrid;fi
  for nt in 8 16 32 64; do
   for r in 1 2 3 4 5; do
    OMP_NUM_THREADS=$nt LCS_MASK_MODE=$mask LCS_BAND=$band LCS_REDUCE=$reduce build/lcs-cpu "$data/$c.cases" > "$out/cpu.txt" 2> "$out/cpu.err"
    cmp "$out/cpu.txt" "$data/$c.lcs-ref"
    awk '/^ms /{print $2}' "$out/cpu.err"
   done > "$out/times.txt"
   med=$(sort -n "$out/times.txt" | awk 'NR==3')
   printf '%s\t%s\t%s\t%s\n' "$c" "$med" "$nt" "$mode" | tee -a "$out/cpu-all.tsv"
  done
 done
 awk -v c="$c" '$1==c' "$out/cpu-all.tsv" | sort -k2,2n | head -1 >> "$out/cpu.tsv"
done
OMP_NUM_THREADS=64 build/lcs-cpu "$data/fuzz/all.cases" plain > "$out/plain.txt" 2> "$out/plain.err"
cmp "$out/plain.txt" "$data/fuzz/all.lcs-ref"
echo 'plain fuzz gate PASS'
