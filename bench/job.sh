#!/usr/bin/env bash
# Slurm job: build, then benchmark corpus/mode pairs.
# Usage: sbatch bench/job.sh <data_dir> [build] <corpus>:<mode> ...
#SBATCH -p class2
#SBATCH -N 1
#SBATCH -c 64
#SBATCH --gres=gpu:1
#SBATCH -t 60
#SBATCH -o bench-%j.log
set -uo pipefail
export PATH=$HOME/opt/llvm/bin:$HOME/.bend/bin:$HOME/.local/bin:$PATH
export BEND_NO_TELEMETRY=1 GIT=${GIT:-$HOME/opt/git/bin/git}
cd "$SLURM_SUBMIT_DIR"
data=$1; shift
nvidia-smi -L; lscpu | grep 'Model name'
for job in "$@"; do
  if [[ $job == build ]]; then bench/build.sh || exit 1; continue; fi
  bench/run.sh "$data" "${job%%:*}" "${job##*:}" "${RUNS:-3}" "${SLOW_RUNS:-1}"
done
