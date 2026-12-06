#!/usr/bin/env bash
# Batch size and real pairs on the grid (scripts/make_batch.sh), node a01 like
# the grid jobs. Submit from cuda/:  sbatch scripts/make_batch.sbatch
#SBATCH --job-name=gd-batch
#SBATCH --partition=class2
#SBATCH --nodelist=a01
#SBATCH --nodes=1
#SBATCH --exclusive
#SBATCH --cpus-per-task=64
#SBATCH --gres=gpu:1
#SBATCH --time=01:00:00
#SBATCH --output=results/batch-%j.out
OUT=results/batch-$SLURM_JOB_ID bash scripts/make_batch.sh
