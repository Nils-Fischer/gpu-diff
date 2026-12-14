#!/usr/bin/env bash
# Timing on one GPU node with all its cores. Median of 5 runs per tool and
# input (3 for the 1-thread baseline). Every output is checked against git's
# minimal changed-line counts (build/oracle) before it is timed.
#
# Run from cuda/ on the course server:
#   srun -p class2 -N 1 --exclusive -c 64 --gres=gpu:1 -t 60 bash scripts/bench.sh
#
# Tools (all time only the diff, with the input already parsed into ids):
#   gpudiff       this program, full minimal diff (warm PCIe link; and --cold)
#   cpudiff       our CPU version of the same algorithm: same reductions, band
#                 and traceback, 32-bit words, OpenMP over pairs. Full diff.
#   lcs-cpu       ../gpu/lcs-cpu.c: the same bit-parallel LCS with the same
#                 reductions, 64-bit words, OpenMP. Length only, no traceback,
#                 so it does less work than gpudiff.
#   xdiff         ../gpu/core.c: git's unmodified xdiffi.c (Myers), OpenMP over
#                 pairs; minimal or default mode as the case file says.
# Writes $OUT/times.tsv (input, tool, threads, median ms), $OUT/env.txt, and
# $OUT/breakdown.tsv: GPU time per kernel and per copy direction (nsys, the
# timed part only, summed over streams).
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=$PATH:/usr/local/cuda/bin
DATA=${DATA:-$HOME/gd-cuda-data}
OUT=${OUT:-results}
mkdir -p "$OUT"
make all > /dev/null || exit 1
gcc -std=c11 -O2 -fopenmp -w -I ../fuzz ../gpu/core.c -o build/xdiff || exit 1
gcc -std=c11 -O3 -march=native -fopenmp -w ../gpu/lcs-cpu.c -o build/lcs-cpu || exit 1
{
  echo "node $(hostname), job ${SLURM_JOB_ID:-none}, cpus ${SLURM_CPUS_ON_NODE:-?}"
  nvidia-smi --query-gpu=name,driver_version,memory.total --format=csv,noheader
  nvcc --version | tail -1
  gcc --version | head -1
  lscpu | grep -E 'Model name|^CPU\(s\)|Thread|Socket'
} > "$OUT/env.txt"
cat "$OUT/env.txt"
export OMP_PROC_BIND=spread OMP_PLACES=threads
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# med <runs> <stderr pattern: awk field after "ms" or "gpudiff:"> command...
med() {
  local runs=$1; shift
  for ((r = 0; r < runs; r++)); do
    "$@" > "$tmp/out" 2> "$tmp/err" || { echo FAIL; return; }
    awk '/^ms /{print $2} /^gpudiff:/{print $4} /^cpudiff:/{print $4}' "$tmp/err"
  done | sort -g | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}'
}
same() { cmp -s "$tmp/out" "$1" && echo ok || echo DIFF; }

printf 'input\ttool\tthreads\tmedian_ms\tcheck\n' > "$OUT/times.tsv"
row() { printf '%s\t%s\t%s\t%s\t%s\n' "$@" | tee -a "$OUT/times.tsv"; }

inputs=()
for f in "$DATA"/real/*/min.cases "$DATA"/real/*/def.cases "$DATA"/sweep/*.cases; do
  [[ -s $f ]] && inputs+=("$f")
done
for f in "${inputs[@]}"; do
  name=${f#"$DATA"/}; name=${name%.cases}
  [[ -s $f.ref ]] || build/oracle "$f" > "$f.ref"
  build/gpudiff --check "$f" > "$tmp/out" 2> "$tmp/err"; c=$(same "$f.ref")
  grep -q 'check: ok' "$tmp/err" || c="$c,invalid"
  row "$name" gpudiff gpu "$(med 5 build/gpudiff "$f")" "$c"
  row "$name" gpudiff-cold gpu "$(med 5 build/gpudiff --cold "$f")" "$c"
  best= bt=
  for nt in 8 16 32 64; do
    m=$(OMP_NUM_THREADS=$nt med 5 build/cpudiff "$f")
    [[ -z $best ]] || awk -v a="$m" -v b="$best" 'BEGIN{exit !(a<b)}' && { best=$m; bt=$nt; }
  done
  OMP_NUM_THREADS=$bt build/cpudiff "$f" > "$tmp/out" 2> /dev/null
  row "$name" cpudiff "$bt" "$best" "$(same "$f.ref")"
  best= bt=
  for nt in 8 16 32 64; do
    m=$(OMP_NUM_THREADS=$nt LCS_REDUCE=1 LCS_MASK_MODE=hybrid med 5 build/lcs-cpu "$f")
    [[ -z $best ]] || awk -v a="$m" -v b="$best" 'BEGIN{exit !(a<b)}' && { best=$m; bt=$nt; }
  done
  OMP_NUM_THREADS=$bt LCS_REDUCE=1 LCS_MASK_MODE=hybrid build/lcs-cpu "$f" > "$tmp/out" 2> /dev/null
  row "$name" lcs-cpu "$bt" "$best" "$(same "$f.ref")"
  best= bt=
  for nt in 8 16 32 64; do
    m=$(OMP_NUM_THREADS=$nt med 5 build/xdiff "$f")
    [[ -z $best ]] || awk -v a="$m" -v b="$best" 'BEGIN{exit !(a<b)}' && { best=$m; bt=$nt; }
  done
  row "$name" xdiff "$bt" "$best" "-"
  row "$name" xdiff-1 1 "$(OMP_NUM_THREADS=1 med 3 build/xdiff "$f")" "-"
done

# Where the GPU time goes, per input (if nsys is there).
if command -v nsys > /dev/null; then
  printf 'input\treduce_ms\teq_ms\tdp_ms\ttrace_ms\th2d_ms\td2h_ms\n' > "$OUT/breakdown.tsv"
  for f in "${inputs[@]}"; do
    name=${f#"$DATA"/}; name=${name%.cases}
    nsys profile --capture-range=cudaProfilerApi -o "$tmp/p" --force-overwrite true \
      build/gpudiff "$f" > /dev/null 2>&1
    nsys stats --report cuda_gpu_kern_sum,cuda_gpu_mem_time_sum --format csv \
      --force-export true "$tmp/p.nsys-rep" > "$tmp/stats.csv" 2>&1
    printf '%s\t%s\n' "$name" "$(python3 -I scripts/breakdown.py "$tmp/stats.csv")" \
      | tee -a "$OUT/breakdown.tsv"
  done
fi

# Full nsys summary on the largest real input.
big=$(ls -S "$DATA"/real/*/min.cases 2>/dev/null | head -1)
if [[ -n $big ]] && command -v nsys > /dev/null; then
  nsys profile -o "$OUT/profile" --force-overwrite true --stats=true build/gpudiff "$big" \
    > "$OUT/nsys.txt" 2>&1 || true
  grep -A20 -E 'cuda_gpu_kern_sum|cuda_gpu_mem_time_sum' "$OUT/nsys.txt" | head -60
fi
echo done
