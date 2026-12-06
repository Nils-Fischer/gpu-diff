#!/usr/bin/env bash
# Batch-size campaign: the five versions, each diff operation of K files done
# as one call; operations run one after another, parallelism only inside one
# operation (one CPU thread or one GPU warp per file of the operation):
#   git        build/xdiff (git's xdiffi.c), 1 thread, files one after another
#              (does not depend on K: measured once per input)
#   myers-cpu  build/xdiff, one thread per file          (K = 1 is git)
#   myers-gpu  build/gpudiff --myers, one warp per file
#   bp-cpu     build/bpcpu, one thread per file
#   bp-gpu     build/gpudiff, one warp per file
# The pairs of an input are cut into consecutive groups of K (the same groups
# for every version); SIZES=FILE cuts them by the sizes listed in FILE instead
# (real commits), then K is written as 0. VERSIONS="..." replaces the four
# versions measured with git (extra: bp-cpu-1, myers-cpu-spin, bp-cpu-spin).
#   1. correctness: git's minimal counts, ungrouped and in groups of 3,
#      compute-sanitizer (git's xdiff: groups give the same edit scripts);
#   2. what each input is (scripts/stats.py);
#   3. times: rounds interleaved over all (version, K) of an input, so a
#      disturbance hits all alike; 5 rounds (3 if a run takes over 15 s, 1 if
#      over 60 s). Reported: the median of the rounds, total of all operations.
# GIT=0 leaves git out of the times (measured by another job of the same
# input); WARM=FILE does the untimed warm-up on FILE instead of the first input.
# CUT="N FILE..." first writes the first N pairs of each FILE to $DATA/cut/
# (scripts/batch_cut.py: <name>-kNNN.cases), for the cells too slow for 200.
# Run from cuda/: ONLY="ladder/L00100-*.cases" sbatch scripts/kgrid.sbatch
# Writes $OUT/stats.tsv and $OUT/times.tsv.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=$PATH:/usr/local/cuda/bin
DATA=${DATA:-$HOME/gd-cuda-data}
OUT=${OUT:-results/kgrid-${SLURM_JOB_ID:-none}}
KS=${KS:-1 2 5 10 20}
mkdir -p "$OUT"
make all > /dev/null || exit 1
gcc -std=c11 -O2 -fopenmp -w -I ../fuzz ../gpu/core.c -o build/xdiff || exit 1
echo "node $(hostname), job ${SLURM_JOB_ID:-none}, $(nvidia-smi --query-gpu=name --format=csv,noheader | head -1)"
export OMP_PROC_BIND=spread OMP_PLACES=threads OMP_NUM_THREADS=64
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
[[ -n ${CUT:-} ]] && { python3 -I scripts/batch_cut.py "$DATA/cut" $CUT || exit 1; }
INPUTS=()
for p in ${ONLY:?ONLY=patterns under DATA}; do
  [[ $p == /* ]] || p=$DATA/$p
  for f in $p; do [[ -s $f ]] && INPUTS+=("$f"); done
done
GRP=()
if [[ -n ${SIZES:-} ]]; then GRP=(GD_SIZES="$SIZES"); KS=0; fi

# 1. Correctness.
fail=0
chk() {  # chk FILE ENV... -- TOOL [OPTIONS]
  local f=$1 e=(); shift
  while [[ $1 != -- ]]; do e+=("$1"); shift; done; shift
  [[ -s $f.ref ]] || build/oracle "$f" > "$f.ref"
  if [[ $1 == xdiff ]]; then
    env "${e[@]}" build/xdiff "$f" 2> "$tmp/err" \
      | awk '/ 0 0$/ && NF == 3 {if (n) print s; n = 1; s = 0; next} {s += $3 + $4} END {print s}' > "$tmp/out"
    cmp -s "$tmp/out" "$f.ref" && return 0
  elif env "${e[@]}" build/$1 --check "${@:2}" "$f" > "$tmp/out" 2> "$tmp/err" \
     && cmp -s "$tmp/out" "$f.ref" && grep -q 'check: ok' "$tmp/err"; then
    return 0
  fi
  fail=$((fail + 1)); echo "FAIL ${e[*]} $* $f"; head -3 "$tmp/err"; return 1
}
TESTS=("$DATA"/test/*.cases)
# git's xdiff on the test inputs: some ask for git's default (non-minimal)
# mode, so its groups of 3 must give the same edit scripts as no groups.
ok=0
for f in "${TESTS[@]}"; do
  GD_GROUP=0 build/xdiff "$f" > "$tmp/a" 2> /dev/null
  GD_GROUP=3 build/xdiff "$f" > "$tmp/b" 2> /dev/null
  if cmp -s "$tmp/a" "$tmp/b"; then ok=$((ok + 1)); else fail=$((fail + 1)); echo "FAIL xdiff groups $f"; fi
done
echo "xdiff groups of 3 = no groups: $ok passed"
for t in "gpudiff" "gpudiff --myers" "bpcpu" "xdiff"; do
  ok=0
  for f in "${TESTS[@]}"; do
    [[ $t == xdiff ]] && continue
    for g in GD_GROUP=0 GD_GROUP=3; do chk "$f" $g -- $t && ok=$((ok + 1)); done
  done
  for f in "${INPUTS[@]}"; do chk "$f" GD_GROUP=0 "${GRP[@]}" -- $t && ok=$((ok + 1)); done
  echo "$t: $ok passed"
done
for opt in "" "--myers"; do
  GD_GROUP=2 compute-sanitizer --tool memcheck --error-exitcode 9 build/gpudiff $opt \
    "$DATA/test/fuzz-edit-1.cases" > /dev/null 2> "$tmp/san"
  echo "memcheck gpudiff $opt (groups of 2): exit $?"
done
[[ $fail == 0 ]] || exit 1

# 2. The inputs.
python3 -I scripts/stats.py "${INPUTS[@]}" | tee "$OUT/stats.tsv"

# 3. Times.
one() {  # one run, prints its total time in ms
  "$@" > /dev/null 2> "$tmp/err" || { echo FAIL; return; }
  awk '/^ms /{print $2} /^gpudiff:/{print $4} /^bpcpu:/{print $4}' "$tmp/err"
}
run() {  # run VERSION K   (in a subshell: the variables stay local)
  local v=$1 k=$2
  (
    export GD_GROUP=$k
    [[ -n ${SIZES:-} ]] && export GD_SIZES=$SIZES
    case $v in
      git)       OMP_NUM_THREADS=1 GD_GROUP=0 one build/xdiff "$f" ;;
      myers-cpu) one build/xdiff "$f" ;;
      myers-gpu) one build/gpudiff --myers "$f" ;;
      bp-cpu)    one build/bpcpu "$f" ;;
      bp-gpu)    one build/gpudiff "$f" ;;
      bp-cpu-1)  OMP_NUM_THREADS=1 one build/bpcpu "$f" ;;           # files one after another
      myers-cpu-spin) OMP_WAIT_POLICY=active one build/xdiff "$f" ;;  # threads kept spinning
      bp-cpu-spin)    OMP_WAIT_POLICY=active one build/bpcpu "$f" ;;  # between operations
    esac
  )
}
ops() {  # number of operations of input $f at K
  if [[ -n ${SIZES:-} ]]; then
    GD_SIZES=$SIZES build/bpcpu "$f" 2>&1 > /dev/null | awk '/^bpcpu:/{print $(NF-1)}'
  else
    awk -v k="$1" 'NR == 1 {print int(($1 + k - 1) / k); exit}' "$f"
  fi
}
med() { tr ' ' '\n' | grep -v '^$' | grep -v FAIL | sort -g | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}'; }
need() { awk -v a="$1" 'BEGIN{print (a == "FAIL" ? 1 : (a + 0 > 60000 ? 1 : (a + 0 > 15000 ? 3 : 5)))}'; }
printf 'input\tversion\tK\toperations\tmedian_ms\truns_ms\n' > "$OUT/times.tsv"
# Warm-up (untimed): every tool once on the first input of the list.
f=${WARM:-${INPUTS[0]}}
[[ $f == /* ]] || f=$DATA/$f
for v in git myers-gpu bp-cpu bp-gpu; do run $v 1 > /dev/null; done
for f in "${INPUTS[@]}"; do
  name=${f#"$DATA"/}; name=${name%.cases}
  jobs=()
  [[ ${GIT:-1} == 0 ]] || jobs=("git 1")
  for k in $KS; do
    for v in ${VERSIONS:-myers-cpu myers-gpu bp-cpu bp-gpu}; do
      [[ $v == myers-cpu && $k == 1 ]] && continue
      jobs+=("$v $k")
    done
  done
  declare -A runs=() rounds=()
  for r in 1 2 3 4 5; do
    for j in "${jobs[@]}"; do
      [[ $r -gt 1 && $r -gt ${rounds[$j]} ]] && continue
      a=$(run $j)
      runs[$j]+=" $a"
      [[ $r == 1 ]] && rounds[$j]=$(need "$a")
    done
  done
  for j in "${jobs[@]}"; do
    set -- $j
    k=$2; [[ $1 == git ]] && k=1
    [[ -n ${SIZES:-} ]] && k=0
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$name" "$1" "$k" "$(ops "$k")" "$(echo "${runs[$j]}" | med)" "${runs[$j]# }" \
      | tee -a "$OUT/times.tsv"
  done
  unset runs rounds
done
echo done
