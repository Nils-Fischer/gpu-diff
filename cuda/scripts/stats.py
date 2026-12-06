"""What each input is: pairs, file length and share of changed lines.

Usage: python3 stats.py CASES...   (each CASES file has its CASES.ref next to
it: git's minimal changed-line count of every pair, made by build/oracle)
Prints one tab-separated row per input:
  input, pairs, median lines per file, longest file, total lines,
  changed % (all changed lines / all lines), median changed % of a pair.
"""
import statistics
import sys


def cases(path):
    with open(path) as f:
        tok = f.read().split()
    pos = 0

    def nxt():
        nonlocal pos
        pos += 1
        return int(tok[pos - 1])

    for _ in range(nxt()):
        nxt(); nxt()  # minimal, indent
        sizes = []
        for _side in range(2):
            n = nxt()
            pos += 2 * n  # id, indent per line
            sizes.append(n)
        yield sizes


def main():
    print("input\tpairs\tmedian_lines\tmax_lines\ttotal_lines\tchanged_pct\tmedian_pair_changed_pct")
    for path in sys.argv[1:]:
        sizes = list(cases(path))
        with open(path + ".ref") as f:
            changed = [int(x) for x in f.read().split()]
        assert len(changed) == len(sizes), path
        files = [n for pair in sizes for n in pair]
        lines = [a + b for a, b in sizes]
        pct = [100.0 * d / t for d, t in zip(changed, lines) if t]
        name = path.split("gd-cuda-data/")[-1].removesuffix(".cases")
        print("%s\t%d\t%d\t%d\t%d\t%.1f\t%.1f" % (
            name, len(sizes), statistics.median(files), max(files), sum(lines),
            100.0 * sum(changed) / max(1, sum(lines)), statistics.median(pct) if pct else 0))


if __name__ == "__main__":
    main()
