#!/usr/bin/env bash
# Phase times (each phase waits for the GPU) and single-case latency probes.
# Not for scoring: the waits add time.
set -uo pipefail
cd "$(dirname "$0")/.."
[[ ${SLURM_JOB_NODELIST:-} == a06 ]] || { echo 'GPU runs require a06 in Slurm'; exit 2; }
bin=${1:?binary}
for c in bun-edit/def bun-port/def git-log/def fuzz/all; do
 echo "== $c"; LCS_TRACE=1 "$bin" "$HOME/gd-data/$c.cases" 2>&1 >/dev/null | grep -v '^[0-9]*$'
 LCS_TRACE=1 "$bin" "$HOME/gd-data/$c.cases" 2>&1 | grep -v '^[0-9]*$'
done
for f in be gl gl0 bp fz; do
 for nr in 0 1; do
  for r in 1 2 3; do
   echo "== probe $f noreduce $nr run $r"
   LCS_NOREDUCE=$nr LCS_TRACE=1 "$bin" "build/probe/$f.cases" > build/probe/$f.out 2> build/probe/$f.err
   grep -v '^[0-9]*$' build/probe/$f.out | grep -E 'k_dp1|wide|k_eq1'; grep -E '^ms|wide_runs' build/probe/$f.err
   cmp <(grep -E '^[0-9]+$' build/probe/$f.out) build/probe/$f.ref || echo "PROBE MISMATCH $f"
  done
 done
done
echo "== numa"
nvidia-smi topo -m 2>&1 | head -5
numactl -H 2>&1 | head -4
for node in 0 1; do
 for r in 1 2 3; do
  echo "numa node $node: $(numactl --cpunodebind=$node --membind=$node "$bin" "$HOME/gd-data/git-log/def.cases" 2>&1 >/dev/null | grep '^ms ')"
 done
done
