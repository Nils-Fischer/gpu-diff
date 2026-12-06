"""Kernels of the wide round from an nsys cuda_gpu_trace CSV: the launches
that start after the last k_trace of the first pass on any other stream.
Prints name and duration (ms). Usage: python3 wide_launches.py TRACE.csv"""
import csv
import sys

rows = []
with open(sys.argv[1]) as f:
    lines = [l for l in f if l.count(",") > 5]
for r in csv.DictReader(lines):
    name = r.get("Name", "")
    if "k_" not in name:
        continue
    start = int(r.get("Start (ns)", 0))
    dur = int(r.get("Duration (ns)", 0))
    strm = r.get("Strm", r.get("Stream", ""))
    rows.append((start, dur, strm, name.split("(")[0]))
if not rows:
    print("no kernel rows")
    sys.exit(0)
rows.sort()
# the wide round starts after the first pass ends (all streams synchronized)
first_end = 0
traces = [r for r in rows if r[3].endswith("k_trace")]
n_first = len({r[2] for r in rows})  # streams used by the first pass
gaps = [(rows[i + 1][0] - (rows[i][0] + rows[i][1]), i) for i in range(len(rows) - 1)]
cut = max(gaps)[1] + 1 if gaps else len(rows)
total = {}
for s, d, st, n in rows[cut:]:
    total[n] = total.get(n, 0) + d
for n, d in sorted(total.items(), key=lambda x: -x[1]):
    print("  %-40s %8.3f ms" % (n[:40], d / 1e6))
