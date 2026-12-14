#!/usr/bin/env bash
#SBATCH --job-name=gd-prof
#SBATCH --partition=class2
#SBATCH --nodes=1
#SBATCH --gres=gpu:1
#SBATCH --time=00:15:00
#SBATCH --output=results/prof-%j.out
bash scripts/profile_wide.sh
