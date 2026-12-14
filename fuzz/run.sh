#!/usr/bin/env bash
# Differential fuzz: main.bend against git's unmodified xdiffi.c.
# Usage: fuzz/run.sh [first_seed] [seed_count] [cases_per_file]
# A failing seed and profile print a repro command.
cd "$(dirname "$0")/.."
first=${1:-1}; seeds=${2:-10}; cases=${3:-200}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0; total=0
for ((s = first; s < first + seeds; s++)); do
  for prof in small edit slide snake heur big hx score bigslide wide; do
    n=$cases; case "$prof" in heur|snake) n=$((cases / 20 + 1));; big) n=1;; hx) n=$((cases / 50 + 1));; bigslide) n=$((cases / 5 + 1));; esac
    uv run python fuzz/gen.py "$s" "$prof" "$n" "$tmp/c.txt"
    ./fuzz/oracle "$tmp/c.txt" > "$tmp/o.txt" || { echo "ORACLE FAIL seed=$s prof=$prof"; fail=1; continue; }
    ./xdiff +RTS --threads 1 --gpu off -RTS "$tmp/c.txt" > "$tmp/b.txt" || { echo "BEND FAIL seed=$s prof=$prof"; fail=1; continue; }
    total=$((total + n))
    if ! cmp -s "$tmp/o.txt" "$tmp/b.txt"; then
      echo "DIFF seed=$s prof=$prof: uv run python fuzz/gen.py $s $prof $n cases.txt"
      diff "$tmp/o.txt" "$tmp/b.txt" | head -12
      fail=1
    fi
  done
done
echo "cases=$total fail=$fail"
exit $fail
