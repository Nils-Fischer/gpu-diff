#!/usr/bin/env bash
# The 2 x 2 comparison in one job, same node, same inputs, every tool doing
# the full minimal diff (the kept lines, checked against git):
#                 CPU                          GPU
#   Myers         xdiff (git's xdiffi.c)       gpudiff --myers
#   bit-parallel  bpcpu                        gpudiff
# plus xdiff on one thread, and lcs-cpu (bit-parallel LCS length only, no
# traceback: a lower bound of the CPU bit-parallel time).
# CPU tools: OpenMP over pairs, best of 8-64 threads.
# Run from cuda/ on the course server: sbatch scripts/bench_myers.sbatch
# Writes $OUT/times_myers.tsv.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=$PATH:/usr/local/cuda/bin
DATA=${DATA:-$HOME/gd-cuda-data}
OUT=${OUT:-results}
mkdir -p "$OUT"
make all > /dev/null || exit 1
gcc -std=c11 -O2 -fopenmp -w -I ../fuzz ../gpu/core.c -o build/xdiff || exit 1
gcc -std=c11 -O3 -march=native -fopenmp -w ../gpu/lcs-cpu.c -o build/lcs-cpu || exit 1
echo "node $(hostname), job ${SLURM_JOB_ID:-none}, $(nvidia-smi --query-gpu=name --format=csv,noheader)"
export OMP_PROC_BIND=spread OMP_PLACES=threads
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# 1. Correctness: every test, sweep and real input, git's minimal counts and
# valid diffs; also without the reductions on the stress cases.
pass=0 fail=0
chk() {
  local f=$1; shift
  [[ -s $f.ref ]] || build/oracle "$f" > "$f.ref"
  if build/gpudiff --myers --check "$@" "$f" > "$tmp/out" 2> "$tmp/err" && cmp -s "$tmp/out" "$f.ref"; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1)); echo "FAIL $f $*"; head -3 "$tmp/err"
  fi
}
for f in "$DATA"/test/*.cases "$DATA"/sweep/*.cases "$DATA"/real/*/*.cases; do
  [[ -s $f ]] && chk "$f"
done
chk "$DATA/test/stress-1.cases" --noreduce
chk "$DATA/test/stress-2.cases" --noreduce
echo "gpudiff --myers: $pass passed, $fail failed"
bp=0
for f in "$DATA"/test/*.cases "$DATA"/sweep/*.cases "$DATA"/real/*/*.cases; do
  [[ -s $f ]] || continue
  if build/bpcpu --check "$f" > "$tmp/out" 2> "$tmp/err" && cmp -s "$tmp/out" "$f.ref"; then bp=$((bp + 1))
  else fail=$((fail + 1)); echo "FAIL bpcpu $f"; head -3 "$tmp/err"; fi
done
echo "bpcpu: $bp passed"
compute-sanitizer --tool memcheck --error-exitcode 9 build/gpudiff --myers "$DATA/test/fuzz-edit-1.cases" > /dev/null 2> "$tmp/san"
echo "compute-sanitizer memcheck --myers: exit $? | $(grep 'ERROR SUMMARY' "$tmp/san" | tail -1)"
[[ $fail == 0 ]] || exit 1

# 2. Times (median of 5; 3 for one thread).
med() {
  local runs=$1; shift
  for ((r = 0; r < runs; r++)); do
    "$@" > /dev/null 2> "$tmp/err" || { echo FAIL; return; }
    awk '/^ms /{print $2} /^gpudiff:/{print $4} /^bpcpu:/{print $4}' "$tmp/err"
  done | sort -g | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}'
}
printf 'input\ttool\tthreads\tmedian_ms\n' > "$OUT/times_myers.tsv"
row() { printf '%s\t%s\t%s\t%s\n' "$@" | tee -a "$OUT/times_myers.tsv"; }
for f in "$DATA"/real/*/min.cases "$DATA"/sweep/*.cases; do
  [[ -s $f ]] || continue
  name=${f#"$DATA"/}; name=${name%.cases}
  row "$name" gpudiff gpu "$(med 5 build/gpudiff "$f")"
  row "$name" gpudiff-myers gpu "$(med 5 build/gpudiff --myers "$f")"
  best= bt=
  for nt in 8 16 32 64; do
    m=$(OMP_NUM_THREADS=$nt med 5 build/bpcpu "$f")
    [[ -z $best ]] || awk -v a="$m" -v b="$best" 'BEGIN{exit !(a<b)}' && { best=$m; bt=$nt; }
  done
  row "$name" bpcpu "$bt" "$best"
  best= bt=
  for nt in 8 16 32 64; do
    m=$(OMP_NUM_THREADS=$nt LCS_REDUCE=1 LCS_MASK_MODE=hybrid med 5 build/lcs-cpu "$f")
    [[ -z $best ]] || awk -v a="$m" -v b="$best" 'BEGIN{exit !(a<b)}' && { best=$m; bt=$nt; }
  done
  row "$name" lcs-cpu "$bt" "$best"
  best= bt=
  for nt in 8 16 32 64; do
    m=$(OMP_NUM_THREADS=$nt med 5 build/xdiff "$f")
    [[ -z $best ]] || awk -v a="$m" -v b="$best" 'BEGIN{exit !(a<b)}' && { best=$m; bt=$nt; }
  done
  row "$name" xdiff "$bt" "$best"
  row "$name" xdiff-1 1 "$(OMP_NUM_THREADS=1 med 3 build/xdiff "$f")"
done

# 3. Where the Myers GPU time goes on the largest real input.
big=$(ls -S "$DATA"/real/*/min.cases 2>/dev/null | head -1)
if [[ -n $big ]] && command -v nsys > /dev/null; then
  nsys profile --capture-range=cudaProfilerApi -o "$tmp/p" --force-overwrite true \
    build/gpudiff --myers "$big" > /dev/null 2>&1
  nsys stats --report cuda_gpu_kern_sum --force-export true "$tmp/p.nsys-rep" 2>&1 | grep -E 'Time|k_' | head -8
fi
echo done
