#!/usr/bin/env bash
# Why the per-column step of the GPU kernels is slow: registers and spills
# of every kernel (ptxas), then Nsight Compute on one launch of k_dp,
# k_trace and k_myers (speed of light, occupancy, warp stall reasons).
# Run from cuda/: sbatch scripts/profile_ncu.sbatch
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=$PATH:/usr/local/cuda/bin
DATA=${DATA:-$HOME/gd-cuda-data}
export TMPDIR=$(mktemp -d -p "$PWD/results")
trap 'rm -rf "$TMPDIR"' EXIT
make all > /dev/null || exit 1
if false; then
echo "== ptxas (registers, spills)"
nvcc -std=c++17 -O3 -arch=sm_75 -Xptxas -v -c gpudiff.cu -o "$TMPDIR/g.o" 2>&1 \
  | grep -E "Compiling entry|registers|spill" | sed -E 's/ptxas info *: //' | cut -c1-150
fi
sec="--section SpeedOfLight --section Occupancy --section LaunchStats --section WarpStateStats --section SchedulerStats --section WarpStateStats --metrics smsp__average_warp_latency_issue_stalled_long_scoreboard,smsp__average_warp_latency_issue_stalled_short_scoreboard,smsp__average_warp_latency_issue_stalled_wait,smsp__average_warp_latency_issue_stalled_barrier,smsp__average_warp_latency_issue_stalled_membar,smsp__average_warp_latency_issue_stalled_lg_throttle,smsp__average_warp_latency_issue_stalled_math_pipe_throttle,smsp__average_warp_latency_issue_stalled_no_instruction,smsp__average_warp_latency_issue_stalled_branch_resolving"
for spec in "real/git-log/min::k_dp" "real/git-log/min::k_trace" "real/git-log/min:--myers:k_myers" \
            "sweep/size-50000::k_dp" "sweep/size-50000:--myers:k_myers"; do
  IFS=: read -r f mode k <<< "$spec"
  echo "== $f $mode $k"
  ncu $sec --kernel-name regex:"$k" --launch-skip 1 --launch-count 1 \
    build/gpudiff $mode "$DATA/$f.cases" > "$TMPDIR/ncu.txt" 2>&1
  grep -E "ERR|Duration|Registers Per|Achieved Occupancy|Theoretical Occupancy|Block Limit|Warp Cycles Per Issued|Issued Warp|No Eligible|Compute \(SM\) Throughput|Memory Throughput|Local Memory|Stall|cycles being stalled|One or More|stalled" "$TMPDIR/ncu.txt" \
    | sed -E 's/^ +//' | cut -c1-200 | head -40
done
true
