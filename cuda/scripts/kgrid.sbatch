#!/usr/bin/env bash
# Batch-size campaign (scripts/kgrid.sh), node a01 like the grid jobs.
# Submit from cuda/:  ONLY="ladder/L00100-*.cases" sbatch --export=ALL scripts/kgrid.sbatch
#SBATCH --job-name=gd-kgrid
#SBATCH --partition=class2
#SBATCH --nodelist=a01
#SBATCH --nodes=1
#SBATCH --exclusive
#SBATCH --cpus-per-task=64
#SBATCH --gres=gpu:1
#SBATCH --time=01:00:00
#SBATCH --output=results/kgrid-%j.out
OUT=results/kgrid-$SLURM_JOB_ID bash scripts/kgrid.sh
