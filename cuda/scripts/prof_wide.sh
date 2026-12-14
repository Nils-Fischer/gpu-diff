#!/usr/bin/env bash
# Where do the wide rounds of gpudiff spend their time on git-log-rw?
# One gpudiff run under Nsight Compute (nsys fails on the nodes): the duration
# and grid size of every kernel, in launch order. The wide rounds run on one
# stream, one kernel after the other, so their durations add up.
# Run from cuda/: srun -p class2 -w a00 --gres=gpu:1 -c 4 -t 00:10:00 bash scripts/prof_wide.sh
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=$PATH:/usr/local/cuda/bin
DATA=${DATA:-$HOME/gd-cuda-data}
OUT=results/prof-wide
mkdir -p "$OUT"
export TMPDIR=$HOME/tmp-nsys; mkdir -p "$TMPDIR"   # /tmp/nvidia is not writable on the nodes
build/gpudiff "$DATA/synth/git-log-rw.cases" 2>&1 > /dev/null | grep '^gpudiff:'
ncu --csv --metrics gpu__time_duration.sum,launch__grid_size \
  build/gpudiff "$DATA/synth/git-log-rw.cases" > "$OUT/ncu.csv" 2> "$OUT/ncu.err"
python3 -I - "$OUT/ncu.csv" <<'PY'
import csv, sys
rows = [l for l in open(sys.argv[1]) if l.startswith('"')]
k = {}
for r in csv.DictReader(rows):
    i = int(r["ID"])
    k.setdefault(i, {"name": r["Kernel Name"][:40]})
    k[i][r["Metric Name"]] = r["Metric Value"].replace(",", "")
    k[i]["unit." + r["Metric Name"]] = r["Metric Unit"]
print("id\tms\tgrid\tkernel")
tot = 0
for i in sorted(k):
    d = float(k[i]["gpu__time_duration.sum"])
    u = k[i]["unit.gpu__time_duration.sum"]
    ms = d / 1e6 if u == "ns" else d / 1e3 if u == "us" else d if u == "ms" else d * 1e3
    tot += ms
    print("%d\t%.2f\t%s\t%s" % (i, ms, k[i]["launch__grid_size"], k[i]["name"]))
print("sum of kernel times: %.1f ms" % tot)
PY
