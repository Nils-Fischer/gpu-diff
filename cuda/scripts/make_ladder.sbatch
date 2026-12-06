#!/usr/bin/env bash
# Inputs of the controlled grid (scripts/make_ladder.sh). Submit from cuda/.
#SBATCH --job-name=gd-ladder-gen
#SBATCH --partition=class2
#SBATCH --nodes=1
#SBATCH --cpus-per-task=64
#SBATCH --time=01:00:00
#SBATCH --output=results/ladder-gen-%j.out
bash scripts/make_ladder.sh
