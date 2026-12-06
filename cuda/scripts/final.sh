#!/usr/bin/env bash
# Final measurement campaign: one job, one node, the final code of the four
# tools of the 2 x 2 comparison, every tool doing the full minimal diff:
#                 CPU                          GPU
#   Myers         xdiff (git's xdiffi.c)       gpudiff --myers
#   bit-parallel  bpcpu                        gpudiff
# Inputs: real corpora, their synthetic twins (scripts/make_synth.sh), sweeps;
# plus xdiff on one thread and lcs-cpu (LCS length only, no traceback).
#   1. correctness of the three tools of ours (git's counts, valid diffs,
#      compute-sanitizer);
#   2. what each input is (scripts/stats.py);
#   3. times. Per input, each CPU tool first picks its thread count (64 down
#      to 1: best of 2 runs each); then 5 rounds, each round runs every
#      tool once in turn (xdiff on one thread: rounds 1-3), so a disturbance
#      hits all tools alike. Reported: the median of the rounds.
# Run from cuda/ on the course server: sbatch scripts/final.sbatch
# Writes $OUT/stats.tsv and $OUT/times.tsv (one column per round).
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=$PATH:/usr/local/cuda/bin
DATA=${DATA:-$HOME/gd-cuda-data}
OUT=${OUT:-results/final-${SLURM_JOB_ID:-none}}
mkdir -p "$OUT"
make all > /dev/null || exit 1
gcc -std=c11 -O2 -fopenmp -w -I ../fuzz ../gpu/core.c -o build/xdiff || exit 1
gcc -std=c11 -O3 -march=native -fopenmp -w ../gpu/lcs-cpu.c -o build/lcs-cpu || exit 1
echo "node $(hostname), job ${SLURM_JOB_ID:-none}, $(nvidia-smi --query-gpu=name --format=csv,noheader | head -1)"
export OMP_PROC_BIND=spread OMP_PLACES=threads
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
INPUTS=("$DATA"/real/*/min.cases "$DATA"/synth/*.cases "$DATA"/sweep/*.cases)
CHECK=("$DATA"/test/*.cases "$DATA"/sweep/*.cases "$DATA"/real/*/*.cases "$DATA"/synth/*.cases)
# ONLY="file.cases ...": measure only these inputs (correctness: test inputs + these)
# (patterns; a relative one is under $DATA)
if [[ -n ${ONLY:-} ]]; then
  INPUTS=()
  for p in $ONLY; do
    [[ $p == /* ]] || p=$DATA/$p
    for f in $p; do INPUTS+=("$f"); done
  done
  CHECK=("$DATA"/test/*.cases "${INPUTS[@]}")
fi
# EXTRA=REGEX: xdiff on one thread and lcs-cpu only for the inputs whose name
# matches (default: all)

# 1. Correctness.
fail=0
chk() {  # chk FILE TOOL [OPTIONS]
  local f=$1; shift
  [[ -s $f.ref ]] || build/oracle "$f" > "$f.ref"
  if build/$1 --check "${@:2}" "$f" > "$tmp/out" 2> "$tmp/err" && cmp -s "$tmp/out" "$f.ref" \
     && grep -q 'check: ok' "$tmp/err"; then
    return 0
  fi
  fail=$((fail + 1)); echo "FAIL $* $f"; head -3 "$tmp/err"; return 1
}
for t in "gpudiff" "gpudiff --myers" "bpcpu"; do
  ok=0
  for f in "${CHECK[@]}"; do
    [[ -s $f ]] && chk "$f" $t && ok=$((ok + 1))
  done
  echo "$t: $ok passed"
done
for opt in "" "--myers"; do
  compute-sanitizer --tool memcheck --error-exitcode 9 build/gpudiff $opt "$DATA/test/fuzz-edit-1.cases" > /dev/null 2> "$tmp/san"
  echo "memcheck gpudiff $opt: exit $?"
done
[[ $fail == 0 ]] || exit 1

# 2. The inputs.
python3 -I scripts/stats.py "${INPUTS[@]}" | tee "$OUT/stats.tsv"

# 3. Times.
one() {  # one run, prints its time in ms
  "$@" > /dev/null 2> "$tmp/err" || { echo FAIL; return; }
  awk '/^ms /{print $2} /^gpudiff:/{print $4} /^bpcpu:/{print $4}' "$tmp/err"
}
pick() {  # best thread count of a CPU tool, 64 down to 1: best of 2 runs per count;
          # stops once one run is 1.3x slower than the best so far
  local best= bt= m a
  for nt in 64 32 16 8 4 2 1; do
    a=$(OMP_NUM_THREADS=$nt one "$@")
    [[ $a == FAIL ]] && continue
    if [[ -n $best ]] && awk -v a="$a" -v b="$best" 'BEGIN{exit !(a>1.3*b)}'; then break; fi
    m=$( { echo "$a"; OMP_NUM_THREADS=$nt one "$@"; } | grep -v FAIL | sort -g | head -1)
    if [[ -z $best ]] || awk -v a="$m" -v b="$best" 'BEGIN{exit !(a<b)}'; then best=$m; bt=$nt; fi
  done
  echo "$bt"
}
med() { tr ' ' '\n' | grep -v '^$' | sort -g | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}'; }
printf 'input\ttool\tthreads\tmedian_ms\truns_ms\n' > "$OUT/times.tsv"
for f in "${INPUTS[@]}"; do
  [[ -s $f ]] || continue
  name=${f#"$DATA"/}; name=${name%.cases}
  tb=$(pick build/bpcpu "$f")
  extra=0; [[ $name =~ ${EXTRA:-.} ]] && extra=1
  tl=-; ((extra)) && tl=$(LCS_REDUCE=1 LCS_MASK_MODE=hybrid pick build/lcs-cpu "$f")
  tx=$(pick build/xdiff "$f")
  declare -A runs=()
  for r in 1 2 3 4 5; do
    runs[gpudiff]+=" $(one build/gpudiff "$f")"
    runs[gpudiff-myers]+=" $(one build/gpudiff --myers "$f")"
    runs[bpcpu]+=" $(OMP_NUM_THREADS=$tb one build/bpcpu "$f")"
    ((extra)) && runs[lcs-cpu]+=" $(OMP_NUM_THREADS=$tl LCS_REDUCE=1 LCS_MASK_MODE=hybrid one build/lcs-cpu "$f")"
    runs[xdiff]+=" $(OMP_NUM_THREADS=$tx one build/xdiff "$f")"
    ((r <= 3 && extra)) && runs[xdiff-1]+=" $(OMP_NUM_THREADS=1 one build/xdiff "$f")"
  done
  tools=(xdiff gpudiff-myers bpcpu gpudiff); ((extra)) && tools+=(lcs-cpu xdiff-1)
  for tool in "${tools[@]}"; do
    case $tool in gpudiff*) th=gpu;; bpcpu) th=$tb;; lcs-cpu) th=$tl;; xdiff) th=$tx;; xdiff-1) th=1;; esac
    printf '%s\t%s\t%s\t%s\t%s\n' "$name" "$tool" "$th" "$(echo "${runs[$tool]}" | med)" "${runs[$tool]# }" \
      | tee -a "$OUT/times.tsv"
  done
  unset runs
done
echo done
