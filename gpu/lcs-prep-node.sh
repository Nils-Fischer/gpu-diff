#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
data=${DATA:-$HOME/gd-data}
mkdir -p build/lcs-results
out=build/lcs-results
: > "$out/cpu.tsv"
: > "$out/default.tsv"
for c in bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min fuzz/all; do
 build/lcs-oracle "$data/$c.cases" > "$data/$c.lcs-ref"
 build/lcs-oracle "$data/$c.cases" default > "$out/default.txt"
 paste "$out/default.txt" "$data/$c.lcs-ref" | awk -v c="$c" '$1>$2 {n++;extra+=$1-$2} END{print c,NR,n+0,extra+0}' | tee -a "$out/default.tsv"
 best=1000000000
 for nt in 8 16 32 64; do
  for r in 1 2 3 4 5; do
   OMP_NUM_THREADS=$nt build/lcs-cpu "$data/$c.cases" > "$out/cpu.txt" 2> "$out/cpu.err"
   cmp "$out/cpu.txt" "$data/$c.lcs-ref"
   awk '/^ms /{print $2}' "$out/cpu.err"
  done > "$out/times.txt"
  med=$(sort -n "$out/times.txt" | awk 'NR==3')
  printf '%s\t%s\t%s\n' "$c" "$med" "$nt" >> "$out/cpu-all.tsv"
  if awk -v a="$med" -v b="$best" 'BEGIN{exit !(a<b)}'; then best=$med;threads=$nt;fi
 done
 printf '%s\t%s\t%s\n' "$c" "$best" "$threads" | tee -a "$out/cpu.tsv"
done
OMP_NUM_THREADS=64 build/lcs-cpu "$data/fuzz/all.cases" plain > "$out/plain.txt" 2> "$out/plain.err"
cmp "$out/plain.txt" "$data/fuzz/all.lcs-ref"
echo 'plain fuzz gate PASS'
