#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
. gpu/cds2-lib.sh
mkdir -p build/hist-results
UV_CACHE_DIR=build/uv-cache uv run python gpu/hist-profile-gen.py
rsh "mkdir -p $rdir/build $rdir/fuzz/vendor $rdir/gpu"
rsync -az fuzz/hist* "$host:$rdir/fuzz/"
rsync -az fuzz/vendor/*histogram* "$host:$rdir/fuzz/vendor/"
rsync -az gpu/hist-* "$host:$rdir/gpu/"
rsync -az build/histogram-profile.inc "$host:$rdir/build/"
rsh "cd $rdir && gcc -std=c11 -O2 -Wall -I fuzz fuzz/hist-oracle.c -o build/hist-oracle && gcc -std=c11 -O2 -Wall -fopenmp -I fuzz gpu/hist-core.c -o build/hist-core && gcc -std=c11 -O2 -Wall -I fuzz gpu/hist-profile.c -o build/hist-profile"
job gd-hist-cpu 30 'bash gpu/hist-prep-node.sh'
rsync -az --include='*/' --include='*.tsv' --include='*.txt' --include='*.ns' --exclude='*' "$host:$rdir/build/hist-results/" build/hist-results/
UV_CACHE_DIR=build/uv-cache uv run python gpu/hist-analyze.py
