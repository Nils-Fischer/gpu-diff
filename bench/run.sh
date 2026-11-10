#!/usr/bin/env bash
# Benchmark one corpus against git. Run on the GPU node after bench/build.sh
# and bench/prep.sh.
# Usage: bench/run.sh <data_dir> <corpus> <mode min|def> [runs] [slow_runs]
# Writes <data>/<corpus>/<mode>.csv (tool,threads,run,parse_ms,diff_ms,wall_ms)
# and prints a correctness line per tool. Each tool runs once to warm up.
# `runs` repeats the fast tools; `slow_runs` the 1-thread Bend and GPU runs.
set -uo pipefail
cd "$(dirname "$0")/.."
data=$1 corpus=$2 mode=$3 runs=${4:-3} slow=${5:-1}
d=$data/$corpus
cases=$d/$mode.cases
nt=$(nproc)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
csv=$d/$mode.csv
echo "tool,threads,run,parse_ms,diff_ms,wall_ms" > "$csv"
min_flag=(); [[ $mode == min ]] && min_flag=(--minimal)

# git ($GIT, else the one on PATH) with no user or system config: myers,
# indent heuristic on (git's defaults)
gitbin=${GIT:-$(command -v git)}
gitc() {
  env -i PATH=/usr/bin:/bin HOME="$out" GIT_CONFIG_NOSYSTEM=1 LC_ALL=C "$gitbin" "$@"
}
echo "$corpus $mode: $(gitc --version), $(head -1 "$cases") leaves, $nt CPUs"
now() { date +%s%N; }

# tool threads runs command...: the command prints "ms [parse] diff ..." on
# stderr (or nothing, then wall time is all we have)
measure() {
  local tool=$1 th=$2 n=$3; shift 3
  local r t0 t1 ms parse diff
  for ((r = 0; r <= n; r++)); do
    t0=$(now)
    "$@" > "$out/$tool.out" 2> "$out/$tool.err"
    local rc=$?
    t1=$(now)
    ms=$(( (t1 - t0) / 1000000 ))
    if ((rc == 124)); then
      echo "$tool: timeout"
      echo "$tool,$th,$r,,,TIMEOUT" >> "$csv"
      return
    fi
    if grep -q '^bend:' "$out/$tool.err"; then
      echo "$tool: $(grep '^bend:' "$out/$tool.err" | head -1)"
      echo "$tool,$th,$r,,,FAIL" >> "$csv"
      return
    fi
    read -r _ a b _ < <(grep '^ms ' "$out/$tool.err")
    # core.c prints "ms <diff> threads n"; bench.bend "ms <parse> <diff> threads n"
    if [[ $b == threads ]]; then parse=; diff=$a; else parse=$a; diff=$b; fi
    [[ $tool == git* ]] && { parse=; diff=; }
    ((r > 0)) && echo "$tool,$th,$r,$parse,$diff,$ms" >> "$csv"
  done
}

# git end to end: read, xprepare, xdiffi, emit the patch (to a file)
(cd "$d" && measure git 1 "$runs" gitc diff --no-index "${min_flag[@]}" a b)
(cd "$d" && measure git-xargs "$nt" "$runs" bash -c \
  "cut -f1 pairs.tsv | xargs -P $nt -I{} env -i PATH=/usr/bin:/bin HOME=$out GIT_CONFIG_NOSYSTEM=1 LC_ALL=C $gitbin diff --no-index ${min_flag[*]} a/{} b/{}")

OMP_NUM_THREADS=1 measure core 1 "$runs" build/core "$cases"
cp "$out/core.out" "$out/ref.out"
OMP_NUM_THREADS=$nt measure core-mt "$nt" "$runs" build/core "$cases"
measure bend "$nt" "$runs" build/xbench +RTS --gpu off -RTS "$cases" cpu
cp "$out/bend.out" "$out/bend-mt.out"
tmo=${TMO:-1200}
measure bend-1 1 "$slow" timeout "$tmo" build/xbench +RTS --threads 1 --gpu off -RTS "$cases" cpu
measure bend-gpu gpu "$slow" timeout "$tmo" build/xgpu +RTS --gpu 22GB -RTS "$cases" gpu

for t in core-mt bend-mt bend-1 bend-gpu; do
  if cmp -s "$out/ref.out" "$out/$t.out"; then echo "$corpus $mode $t: output equals git's xdiffi.c"
  else echo "$corpus $mode $t: OUTPUT DIFFERS"; fi
done
if [[ $mode == min ]]; then
  (cd "$d" && gitc diff --no-index --minimal --numstat a b > "$out/numstat.txt")
  echo -n "$corpus $mode cost vs git diff --minimal: "
  uv run python bench/prepare.py cost "$out/ref.out" "$d/$mode.order" "$out/numstat.txt"
fi
column -s, -t "$csv"
