#!/usr/bin/env bash
# One exclusive a06 job: real-Git check, references, medians, CPU profiles.
set -euo pipefail
cd "$(dirname "$0")/.."
data=${DATA:-$HOME/gd-data}
work=build/hist-results
mkdir -p "$work" "$data/histogram"
export UV_CACHE_DIR=build/uv-cache
export PATH="$HOME/.local/bin:$PATH"
uv run python gpu/hist-integration.py | tee "$work/git-check.txt"
: > "$work/times.tsv"
: > "$work/best.tsv"
printf 'corpus\tthreads\tmedian_ms\truns_ms\tlargest_case_ms\tlargest_case_index\n' >> "$work/times.tsv"
for cm in bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min fuzz/all; do
  name=${cm//\//-}
  c=$data/$cm.cases
  build/hist-oracle "$c" > "$work/$name.ref"
  for nt in 1 8 16 32 64; do
    ts=()
    for r in 1 2 3 4 5; do
      OMP_NUM_THREADS=$nt OMP_PROC_BIND=spread OMP_PLACES=threads build/hist-core "$c" "$work/$name-$nt-$r.ns" > "$work/core.out" 2> "$work/core.err"
      cmp "$work/core.out" "$work/$name.ref"
      ts+=("$(awk '/^ms /{print $2}' "$work/core.err")")
    done
    med=$(printf '%s\n' "${ts[@]}" | sort -n | awk 'NR==3')
    largest=$(awk 'BEGIN{m=0} $1>m{m=$1;i=NR-1} END{printf "%.6f\t%d",m/1e6,i}' "$work/$name-$nt-3.ns")
    printf '%s\t%s\t%s\t%s\t%s\n' "$cm" "$nt" "$med" "${ts[*]}" "$largest" | tee -a "$work/times.tsv"
  done
  build/hist-profile "$c" "$work/$name.nodes.tsv" > "$work/profile.out" 2> "$work/$name.profile.txt"
  cmp "$work/profile.out" "$work/$name.ref"
  mkdir -p "$data/histogram/$(dirname "$cm")"
  cp "$work/$name.ref" "$data/histogram/$cm.ref"
done
