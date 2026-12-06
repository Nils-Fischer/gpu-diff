#!/usr/bin/env bash
#SBATCH --job-name=gd-ncu
#SBATCH --partition=class2
#SBATCH --nodes=1
#SBATCH --gres=gpu:1
#SBATCH --time=00:15:00
#SBATCH --output=results/ncu-%j.out
bash scripts/profile_ncu.sh
