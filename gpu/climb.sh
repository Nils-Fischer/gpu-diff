#!/usr/bin/env bash
# One hill-climbing attempt on gpu/xdiff.mojo: build, gate, score, log.
# Usage: gpu/climb.sh "<what this attempt changed>" [runs]
# Needs gpu/prep.sh once. Gate: every output (the fuzz set once, each corpus
# `runs` times) must equal git's xdiffi.c byte for byte, and stderr must say
# "gpu_cases <n> of <n>": the Myers search ran on the GPU for every case. Score: the geometric
# mean over the six corpora of (median Mojo diff ms / median core ms), lower
# is better. Status: keep (passes and beats the best kept score by more than
# 2%), drop (passes, not better), fail. Every attempt adds a row to
# gpu/log.tsv. After keep, commit; after drop or fail, revert.
set -uo pipefail
# Runs of this on the Mac's GPU crashed the Mac three times (WindowServer
# watchdog panic, 2026-11-10 and -11). Use gpu/climb-cds2.sh.
[[ ${MAC_GPU:-} == 1 ]] || { echo "gpu/climb.sh runs the GPU on this Mac, which crashed it. Use gpu/climb-cds2.sh (MAC_GPU=1 to force)."; exit 1; }
cd "$(dirname "$0")/.."
note=${1:?usage: gpu/climb.sh "<note>" [runs]}
runs=${2:-5}
data=${DATA:-$HOME/gd-data}
mojo=${MOJO:-$HOME/mojo-smoke/.venv/bin/mojo}
log=gpu/log.tsv
bin=build/xdiff_mojo
corpora=(bun-edit/def bun-edit/min bun-port/def bun-port/min git-log/def git-log/min)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p build
[[ -s $log ]] || printf 'date\trev\tstatus\tscore\t%s\tfuzz\tnote\n' "${corpora[*]}" | tr ' ' '\t' > "$log"
rev=$(git rev-parse --short HEAD)
git diff --quiet HEAD -- gpu/xdiff.mojo || rev="$rev+"

row() { # status score medians... (one per corpus, then fuzz)
  local st=$1 sc=$2
  shift 2
  local cols=("$@")
  while ((${#cols[@]} < ${#corpora[@]} + 1)); do cols+=(-); done
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$(date +%F\ %T)" "$rev" "$st" "$sc" \
    "$(printf '%s\t' "${cols[@]}" | command sed 's/\t$//')" "$note" >> "$log"
}
fail() { echo "FAIL: $1"; row fail - "${meds[@]+"${meds[@]}"}"; exit 1; }
run() { # cases_file ref_file -> prints diff ms, or fails
  timeout "${TMO:-120}" "$bin" "$1" > "$tmp/out" 2> "$tmp/err" || return 1
  cmp -s "$tmp/out" "$2" || return 2
  # The Myers search must run on the GPU for every case.
  awk '/^gpu_cases / {seen = 1; if ($2 != $4) bad = 1} END {exit !(seen && !bad)}' "$tmp/err" || return 3
  awk '/^ms /{print $2}' "$tmp/err"
}
median() { sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}'; }

meds=()
if ! "$mojo" build gpu/xdiff.mojo -o "$bin" > "$tmp/build" 2>&1; then
  grep -A4 'error:' "$tmp/build" | head -20
  fail build
fi

fz=$(run "$data/fuzz/all.cases" "$data/fuzz/all.ref") || fail "fuzz (exit $?; 1 crash/timeout, 2 output differs, 3 not all cases on GPU)"

# Rounds go over all corpora, so slow drift hits every corpus alike.
declare -A ms
for ((r = 1; r <= runs; r++)); do
  for c in "${corpora[@]}"; do
    t=$(run "$data/$c.cases" "$data/$c.ref") || fail "$c run $r (exit $?)"
    ms[$c]+="$t "
  done
done
score=0
for c in "${corpora[@]}"; do
  m=$(printf '%s\n' ${ms[$c]} | median)
  meds+=("$m")
  base=$(awk -v c="$c" '$1 == c {print $2}' "$data/core.tsv")
  printf '%-13s %9.2f ms   core %5s ms   x%.2f\n' "$c" "$m" "$base" "$(echo "$m / $base" | bc -l)"
done
meds+=("$fz")
score=$(for i in "${!corpora[@]}"; do
  awk -v c="${corpora[$i]}" '$1 == c {print $2}' "$data/core.tsv"; done |
  paste - <(printf '%s\n' "${meds[@]:0:${#corpora[@]}}") |
  awk '{s += log($2 / $1)} END{printf "%.4f", exp(s / NR)}')
best=$(awk -F'\t' 'NR > 1 && $3 == "keep" {print $4}' "$log" | sort -n | head -1)
status=keep
if [[ -n $best ]] && awk -v s="$score" -v b="$best" 'BEGIN{exit !(s > b * 0.98)}'; then status=drop; fi
row "$status" "$score" "${meds[@]}"
echo "fuzz ${fz} ms. score ${score} (best kept ${best:-none}): ${status^^}"
