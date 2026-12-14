#!/usr/bin/env bash
# Correctness without a GPU, in under a minute. On fuzz inputs, BP CPU and the
# GPU code of BP GPU and Myers GPU run on the CPU (cpudiff --emu, same core.h)
# must give, for every pair, git's minimal changed-line count (build/oracle,
# git's own xdiff in minimal mode). The full test on the GPU is
# cuda/scripts/test.sh.
set -uo pipefail
cd "$(dirname "$0")/../cuda"
make -s cpu || exit 1
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2}
fail=0
for p in small edit slide heur wide; do
  n=100; case $p in heur) n=6;; esac
  python3 -I ../fuzz/gen.py 1 "$p" "$n" "$T/$p.cases"
  build/oracle "$T/$p.cases" > "$T/ref"
  for tool in "build/bpcpu --check" "build/cpudiff --emu --check" "build/cpudiff --emu --myers --check"; do
    if $tool "$T/$p.cases" 2> /dev/null | cmp -s - "$T/ref"; then
      echo "ok    $p  $tool"
    else
      echo "FAIL  $p  $tool"; fail=1
    fi
  done
done
[ $fail = 0 ] && echo "all versions give git's minimal diff"
exit $fail
