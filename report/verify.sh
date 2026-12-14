#!/usr/bin/env bash
# Rebuild every number and figure of the report from the archived measurements
# in cuda/results/ and check that they are the committed ones.
# Needs python3 with matplotlib and numpy.
set -euo pipefail
cd "$(dirname "$0")"
python3 figs.py > /dev/null
git diff --exit-code --stat -- numbers.tex fig_*.pdf
echo "report numbers and figures match cuda/results"
