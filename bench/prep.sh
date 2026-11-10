#!/usr/bin/env bash
# Write the ordered case files for every corpus and mode.
# Usage: bench/prep.sh <data_dir>   (holds bun-port, bun-edit, git-log)
# Per corpus c and mode m (min, def): <data>/<c>/<m>.cases, <m>.order.
set -euo pipefail
cd "$(dirname "$0")/.."
data=$1
mkdir -p build
gcc -std=c11 -O2 -fopenmp -w -I fuzz bench/core.c -o build/core
for c in bun-port bun-edit git-log; do
  for m in min def; do
    d=$data/$c
    uv run python bench/prepare.py cases "$d" "$([[ $m == min ]] && echo 1 || echo 0)" "$d/$m.nat"
    OMP_NUM_THREADS=1 build/core "$d/$m.nat" "$d/$m.ns" > /dev/null
    uv run python bench/prepare.py order "$d/$m.nat" "$d/$m.ns" "$d/$m.cases" "$d/$m.order"
    echo "$c $m: $(head -1 "$d/$m.cases") leaves, $(du -h "$d/$m.cases" | cut -f1)"
  done
done
