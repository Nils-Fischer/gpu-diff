#!/usr/bin/env bash
# Final measurement campaign (scripts/final.sh) on node a00, whole node.
# Submit from cuda/:  sbatch scripts/final.sbatch
# Output: results/final-<job>.out, results/final-<job>/{stats,times}.tsv
#SBATCH --job-name=gd-final
#SBATCH --partition=class2
#SBATCH --nodelist=a00
#SBATCH --nodes=1
#SBATCH --exclusive
#SBATCH --cpus-per-task=64
#SBATCH --gres=gpu:1
#SBATCH --time=01:00:00
#SBATCH --output=results/final-%j.out
bash scripts/final.sh
