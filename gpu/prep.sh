#!/usr/bin/env bash
# One-time setup for gpu/climb.sh on this machine. Builds git's xdiffi.c
# (build/core_fair from gpu/core.c, build/oracle), writes the reference output of every corpus,
# makes one fuzz case file with its reference, and times core_fair.
# Usage: gpu/prep.sh [data_dir]   (default ~/gd-data; the corpora's .cases
# files come from cds2:~/gd-data, see HANDOFF.md "Benchmark")
set -euo pipefail
cd "$(dirname "$0")/.."
data=${1:-$HOME/gd-data}
omp=${OMP_PREFIX:-/opt/homebrew/opt/libomp}
mkdir -p build "$data/fuzz"
clang -std=c11 -O2 -w -Xpreprocessor -fopenmp -I"$omp/include" -I fuzz gpu/core.c \
  -L"$omp/lib" -lomp -o build/core_fair
clang -std=c11 -O2 -w -I fuzz fuzz/oracle.c -o build/oracle

# Fuzz set: fuzz/run.sh's profiles and counts for seeds 1-10, plus 200 hx
# cases for seeds 11-12 (the snake_down mutant needed that many).
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for s in $(seq 1 10); do
  for prof in small edit slide snake heur big hx score bigslide wide; do
    n=200
    case "$prof" in heur | snake) n=11 ;; big) n=1 ;; hx) n=5 ;; bigslide) n=41 ;; esac
    uv run python fuzz/gen.py "$s" "$prof" "$n" "$tmp/$s.$prof.txt"
  done
done
for s in 11 12; do uv run python fuzz/gen.py "$s" hx 200 "$tmp/$s.hx.txt"; done
uv run python - "$data/fuzz/all.cases" "$tmp"/*.txt <<'EOF'
import sys
total, body = 0, []
for p in sys.argv[2:]:
    lines = open(p).read().splitlines()
    total += int(lines[0])
    body += lines[1:]
open(sys.argv[1], "w").write(f"{total}\n" + "\n".join(body) + "\n")
print("fuzz cases", total)
EOF

# References, and core_fair's median diff ms over 5 runs on all cores.
nt=$(sysctl -n hw.ncpu)
: > "$data/core.tsv"
for cm in bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min fuzz/all; do
  c=$data/$cm.cases
  build/oracle "$c" > "$data/$cm.ref"
  ts=()
  for r in 1 2 3 4 5; do
    OMP_NUM_THREADS=$nt build/core_fair "$c" > "$tmp/core.out" 2> "$tmp/core.err"
    cmp -s "$tmp/core.out" "$data/$cm.ref" || { echo "core differs from oracle on $cm"; exit 1; }
    ts+=("$(awk '/^ms /{print $2}' "$tmp/core.err")")
  done
  med=$(printf '%s\n' "${ts[@]}" | sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}')
  printf '%s\t%s\n' "$cm" "$med" | tee -a "$data/core.tsv"
done
