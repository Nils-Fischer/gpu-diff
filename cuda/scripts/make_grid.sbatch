#!/usr/bin/env bash
# Inputs of the curves (scripts/make_grid.sh). Submit from cuda/.
#SBATCH --job-name=gd-grid-gen
#SBATCH --partition=class2
#SBATCH --nodelist=a01
#SBATCH --nodes=1
#SBATCH --cpus-per-task=16
#SBATCH --time=00:40:00
#SBATCH --output=results/grid-gen-%j.out
bash scripts/make_grid.sh
