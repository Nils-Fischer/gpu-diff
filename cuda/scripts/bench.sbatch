#!/usr/bin/env bash
# Batch job: correctness (scripts/test.sh), then timing (scripts/bench.sh) if
# every test passes. Whole node: the CPU baselines use all cores.
# Submit from cuda/:  sbatch scripts/bench.sbatch
# Output: results/bench-<job>.out, results/times.tsv, results/breakdown.tsv,
# results/env.txt
#SBATCH --job-name=gd-bench
#SBATCH --partition=class2
#SBATCH --nodes=1
#SBATCH --exclusive
#SBATCH --cpus-per-task=64
#SBATCH --gres=gpu:1
#SBATCH --time=01:00:00
#SBATCH --output=results/bench-%j.out
bash scripts/test.sh && bash scripts/bench.sh
