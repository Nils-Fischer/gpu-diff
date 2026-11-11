#!/usr/bin/env bash
# Runs on the GPU node, inside the Slurm job of gpu/prep-cds2.sh. Writes the
# reference output of every corpus and of the fuzz set (build/oracle), and
# core_fair's best median diff ms to $data/core-a06.tsv: 5 runs at each of
# 8, 16, 32 and 64 threads, the lowest median wins (column 3: its threads).
# 64 threads is not always best here: on bun-edit 8 threads is 2x faster.
set -euo pipefail
cd "$(dirname "$0")/.."
data=${DATA:-$HOME/gd-data}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
: > "$data/core-a06.tsv"
for cm in bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min fuzz/all; do
  c=$data/$cm.cases
  build/oracle "$c" > "$data/$cm.ref"
  best=
  for nt in 8 16 32 64; do
    ts=()
    for r in 1 2 3 4 5; do
      OMP_NUM_THREADS=$nt build/core_fair "$c" > "$tmp/core.out" 2> "$tmp/core.err"
      cmp -s "$tmp/core.out" "$data/$cm.ref" || { echo "core differs from oracle on $cm"; exit 1; }
      ts+=("$(awk '/^ms /{print $2}' "$tmp/core.err")")
    done
    med=$(printf '%s\n' "${ts[@]}" | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
    if [[ -z $best ]] || awk -v m="$med" -v b="$best" 'BEGIN{exit !(m < b)}'; then best=$med bnt=$nt; fi
  done
  printf '%s\t%s\t%s\n' "$cm" "$best" "$bnt" | tee -a "$data/core-a06.tsv"
done
