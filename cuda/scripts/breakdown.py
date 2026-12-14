"""GPU time per kernel and per copy direction from `nsys stats` CSV output.

Usage: python3 breakdown.py STATS_CSV
STATS_CSV: output of
  nsys stats --report cuda_gpu_kern_sum,cuda_gpu_mem_time_sum --format csv REP
Prints one tab-separated line: reduce eq dp trace h2d d2h (ms, summed over
all launches and streams; NA if missing). Streams overlap, so the sum can
exceed the wall time.
"""
import csv
import sys

COLS = ["reduce", "eq", "dp", "trace", "h2d", "d2h"]


def key(name):
    for k, part in (("reduce", "k_reduce"), ("eq", "k_eq"), ("dp", "k_dp"), ("trace", "k_trace"),
                    ("h2d", "Host-to-Device"), ("d2h", "Device-to-Host")):
        if part in name:
            return k
    return None


def main():
    total = dict.fromkeys(COLS, 0.0)
    seen = set()
    with open(sys.argv[1], newline="") as f:
        for row in csv.reader(f):
            if len(row) < 3 or not row[1].replace(",", "").isdigit():
                continue
            k = key(row[-1])
            if k:
                total[k] += int(row[1].replace(",", "")) / 1e6
                seen.add(k)
    print("\t".join(f"{total[k]:.3f}" if k in seen else "NA" for k in COLS))


if __name__ == "__main__":
    main()
