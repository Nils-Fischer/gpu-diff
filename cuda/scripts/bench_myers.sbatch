#!/usr/bin/env bash
# Batch job: Myers on the GPU (gpudiff --myers), its correctness, then the
# times of both GPU strategies and git's CPU Myers. Whole node.
# Submit from cuda/:  sbatch scripts/bench_myers.sbatch
# Output: results/myers-<job>.out, results/times_myers.tsv
#SBATCH --job-name=gd-myers
#SBATCH --partition=class2
#SBATCH --nodes=1
#SBATCH --exclusive
#SBATCH --cpus-per-task=64
#SBATCH --gres=gpu:1
#SBATCH --time=01:00:00
#SBATCH --output=results/myers-%j.out
bash scripts/bench_myers.sh
