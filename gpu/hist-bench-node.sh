#!/usr/bin/env bash
# Gate and timing on the GPU node, inside the Slurm job of gpu/climb-cds2.sh.
# Usage: gpu/hist-bench-node.sh <bin> [runs]
# Prints "fuzz <ms>", then "<corpus> <median ms>" for each corpus. Gate: every
# output equals git's histogram C code byte for byte, and stderr says "gpu_cases <n>
# of <n>". On a failure it prints "FAIL <reason>" and exits 1.
set -uo pipefail
bin=${1:?usage: gpu/hist-bench-node.sh <bin> [runs]}
runs=${2:-5}
data=${DATA:-$HOME/gd-data}
corpora=(bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min)
mkdir -p build
tmp=$(mktemp -d build/hist-bench.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
run() { # cases_file ref_file -> prints diff ms, or fails
  timeout "${TMO:-120}" "$bin" "$1" > "$tmp/out" 2> "$tmp/err" || return 1
  cmp -s "$tmp/out" "$2" || return 2
  expected=$(awk 'NR==1 {print $1; exit}' "$1")
  awk -v n="$expected" '/^gpu_cases / {seen = 1; if ($2 != n || $4 != n) bad = 1} END {exit !(seen && !bad)}' "$tmp/err" || return 3
  cat "$tmp/err" >&2
  awk '/^ms /{print $2}' "$tmp/err"
}
median() { sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}'; }
why="exit codes: 1 crash or timeout, 2 output differs, 3 not all cases on the GPU"

nvidia-smi -L >&2
fz=$(run "$data/fuzz/all.cases" "$data/histogram/fuzz/all.ref") || { echo "FAIL fuzz (exit $?; $why)"; cat "$tmp/err"; exit 1; }
echo "fuzz $fz"
# Rounds go over all corpora, so slow drift hits every corpus alike.
declare -A ms
for ((r = 1; r <= runs; r++)); do
  for c in "${corpora[@]}"; do
    t=$(run "$data/$c.cases" "$data/histogram/$c.ref") || { echo "FAIL $c run $r (exit $?; $why)"; cat "$tmp/err"; exit 1; }
    ms[$c]+="$t "
  done
done
for c in "${corpora[@]}"; do echo "$c $(printf '%s\n' ${ms[$c]} | median)"; done
