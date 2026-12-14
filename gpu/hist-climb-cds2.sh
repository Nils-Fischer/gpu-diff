#!/usr/bin/env bash
# One hill-climbing attempt on gpu/hist.mojo, run on cds2's TITAN RTX.
# Usage: gpu/hist-climb-cds2.sh "<what this attempt changed>" [runs]
# Run it on this Mac; it never runs the GPU binary here. Needs
# gpu/hist-prep-cds2.sh once. It copies gpu/hist.mojo to cds2:~/gd-mojo, builds
# it on the login node for nvidia:sm_75, and runs gpu/hist-bench-node.sh in one
# exclusive Slurm job on a06. Gate as gpu/climb.sh: every output (the fuzz
# set once, each corpus `runs` times) equals git's histogram C code byte for byte, and
# stderr says "gpu_cases <n> of <n>". Score: the geometric mean over the six
# corpora of (median Mojo diff ms / median core_fair ms on a06 at its best
# thread count, gpu/hist-core-a06.tsv), lower is better. Status: keep (passes and beats
# the best kept score in gpu/hist-log-cds2.tsv by more than 2%), drop, fail.
# Every attempt adds a row to gpu/hist-log-cds2.tsv.
set -uo pipefail
cd "$(dirname "$0")/.."
note=${1:?usage: gpu/hist-climb-cds2.sh "<note>" [runs]}
runs=${2:-5}
log=gpu/hist-log-cds2.tsv
base=gpu/hist-core-a06.tsv
corpora=(bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min)
mkdir -p build
tmp=$(mktemp -d build/hist-climb.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
[[ -s $base ]] || { echo "no $base: run gpu/hist-prep-cds2.sh"; exit 1; }
[[ -s $log ]] || printf 'date\trev\tstatus\tscore\t%s\tfuzz\tnote\n' "${corpora[*]}" | tr ' ' '\t' > "$log"
rev=$(git rev-parse --short HEAD)
if ! git ls-files --error-unmatch gpu/hist.mojo >/dev/null 2>&1 || ! git diff --quiet HEAD -- gpu/hist.mojo gpu/hist-bridge.c; then rev="$rev+"; fi

. gpu/cds2-lib.sh
row() { # status score medians... (one per corpus, then fuzz)
  local st=$1 sc=$2
  shift 2
  local cols=("$@")
  while ((${#cols[@]} < ${#corpora[@]} + 1)); do cols+=(-); done
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$(date +%F\ %T)" "$rev" "$st" "$sc" \
    "$(printf '%s\t' "${cols[@]}" | command sed 's/\t$//')" "$note" >> "$log"
}
fail() { echo "FAIL: $1"; row fail - "${meds[@]+"${meds[@]}"}"; exit 1; }

meds=()
copied=0
for attempt in 1 2 3 4 5 6; do
  if rsync -q gpu/hist.mojo gpu/hist-bridge.c gpu/hist-bench-node.sh "$host:$rdir/gpu/"; then copied=1; break; fi
  sleep 2
done
((copied)) || fail "copy to $host after retries"
if ! rsh "cd $rdir && gcc -std=c11 -O2 -I fuzz -fopenmp -fPIC -c gpu/hist-bridge.c -o build/hist-bridge.o && ~/mojo-smoke/.venv/bin/mojo build --target-accelerator nvidia:sm_75 \
    gpu/hist.mojo -Xlinker build/hist-bridge.o -Xlinker -lgomp -o build/hist_mojo" > "$tmp/build" 2>&1; then
  grep -A4 'error:' "$tmp/build" | head -20
  fail build
fi
job gd-hist-climb "${JOBMIN:-20}" "bash gpu/hist-bench-node.sh build/hist_mojo $runs" > "$tmp/res" 2> "$tmp/job"
cp "$tmp/res" build/hist-last-results.txt
cp "$tmp/job" build/hist-last-job.txt
if grep -q '^FAIL' "$tmp/res"; then
  command sed -n '/^FAIL/,$p' "$tmp/res"
  fail "$(grep -m1 '^FAIL' "$tmp/res" | cut -c6-)"
fi
fz=$(awk '$1 == "fuzz" {print $2}' "$tmp/res")
for c in "${corpora[@]}"; do meds+=("$(awk -v c="$c" '$1 == c {print $2}' "$tmp/res")"); done
for m in "$fz" "${meds[@]}"; do
  [[ -n $m ]] || { tail -5 "$tmp/job"; meds=(); fail "job gave no result"; }
done
for i in "${!corpora[@]}"; do
  c=${corpora[$i]}
  b=$(awk -v c="$c" '$1 == c {print $2}' "$base")
  printf '%-13s %9.2f ms   core %7s ms   x%.2f\n' "$c" "${meds[$i]}" "$b" "$(echo "${meds[$i]} / $b" | bc -l)"
done
score=$(for c in "${corpora[@]}"; do awk -v c="$c" '$1 == c {print $2}' "$base"; done |
  paste - <(printf '%s\n' "${meds[@]}") |
  awk '{s += log($2 / $1)} END{printf "%.4f", exp(s / NR)}')
meds+=("$fz")
best=$(awk -F'\t' 'NR > 1 && $3 == "keep" {print $4}' "$log" | sort -n | head -1)
status=keep
if [[ -n $best ]] && awk -v s="$score" -v b="$best" 'BEGIN{exit !(s >= b * 0.98)}'; then status=drop; fi
row "$status" "$score" "${meds[@]}"
echo "fuzz ${fz} ms. score ${score} (best kept ${best:-none}): ${status}"
