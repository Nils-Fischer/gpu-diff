#!/usr/bin/env bash
# Correctness on a GPU node. For every input, gpudiff must print git's
# minimal changed-line count for every case (cmp with build/oracle), and
# --check must find every diff valid. Ends with compute-sanitizer runs.
#
# Run from cuda/ on the course server (build and runs inside the job):
#   srun -p class2 -N 1 --gres=gpu:1 -t 30 bash scripts/test.sh
# Inputs and references go to $DATA (default ~/gd-cuda-data), made once.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=$PATH:/usr/local/cuda/bin
DATA=${DATA:-$HOME/gd-cuda-data}
echo "node $(hostname), $(nvidia-smi --query-gpu=name,driver_version --format=csv,noheader)"
make all || exit 1

# Inputs: the fuzz profiles of the Myers work, large random cases, the sweeps,
# and the real corpora if they are in $DATA/real.
mkdir -p "$DATA/test"
for s in 1 2; do
  for p in small edit slide snake heur hx score bigslide wide; do
    f=$DATA/test/fuzz-$p-$s.cases
    case $p in heur|snake) n=6;; hx) n=3;; *) n=100;; esac
    [[ -s $f ]] || python3 -I ../fuzz/gen.py "$s" "$p" "$n" "$f"
  done
  f=$DATA/test/stress-$s.cases
  [[ -s $f ]] || python3 -I scripts/stress.py "$s" 60 "$f"
done
[[ -s $DATA/test/fuzz-big-1.cases ]] || python3 -I ../fuzz/gen.py 1 big 1 "$DATA/test/fuzz-big-1.cases"
[[ -d $DATA/sweep ]] || python3 -I scripts/gen_sweep.py "$DATA/sweep"

pass=0 fail=0
run() {  # run <input> [gpudiff options]
  local f=$1; shift
  [[ -s $f.ref ]] || build/oracle "$f" > "$f.ref"
  if build/gpudiff --check "$@" "$f" > /tmp/gd.out.$$ 2> /tmp/gd.err.$$ && cmp -s /tmp/gd.out.$$ "$f.ref"; then
    pass=$((pass + 1)); echo "PASS $(basename "$f") $* | $(head -1 /tmp/gd.err.$$)"
  else
    fail=$((fail + 1)); echo "FAIL $(basename "$f") $*"; head -5 /tmp/gd.err.$$
  fi
}
for f in "$DATA"/test/*.cases "$DATA"/sweep/*.cases "$DATA"/real/*/*.cases; do
  [[ -s $f ]] && run "$f"
done
run "$DATA/test/stress-1.cases" --noreduce
run "$DATA/test/stress-1.cases" --streams 1 --chunks 1
run "$DATA/test/stress-1.cases" --cold
run "$DATA/sweep/batch-4096.cases" --streams 8 --chunks 32
rm -f /tmp/gd.out.$$ /tmp/gd.err.$$
echo "gpudiff: $pass passed, $fail failed"

# Memory errors and shared-memory races (small inputs: the tools are slow).
for tool in memcheck racecheck; do
  compute-sanitizer --tool $tool --error-exitcode 9 build/gpudiff "$DATA/test/fuzz-edit-1.cases" > /dev/null 2> /tmp/gd.san.$$
  echo "compute-sanitizer $tool: exit $? | $(grep -E 'ERROR SUMMARY|RACECHECK SUMMARY' /tmp/gd.san.$$ | tail -1)"
done
rm -f /tmp/gd.san.$$
[[ $fail == 0 ]]
