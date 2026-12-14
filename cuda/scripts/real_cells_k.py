"""Where the pairs of a real input fall on the grid, and how many files their diff has.

Usage: python3 real_cells_k.py CASES SIZES   (with CASES.ref)
SIZES: the number of files of each diff, in the order of the pairs (one diff
per commit). Each pair goes to its cell as in real_cells.py. Prints, per cell,
the number of pairs and the median number of files K of their diffs.
"""
import os
import statistics
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from real_cells import LENS, PCTS, nearest  # noqa: E402


def main():
    path, sizes_path = sys.argv[1], sys.argv[2]
    with open(path) as f:
        tok = f.read().split()
    with open(path + ".ref") as f:
        ref = [int(x) for x in f.read().split()]
    ks = []
    for k in (int(x) for x in open(sizes_path).read().split()):
        ks += [k] * k
    n_pairs = int(tok[0])
    assert len(ks) == n_pairs, (len(ks), n_pairs)
    cell = {}
    pos = 1
    for i in range(n_pairs):
        pos += 2
        sizes = []
        for _side in range(2):
            n = int(tok[pos])
            sizes.append(n)
            pos += 1 + 2 * n
        if ref[i] == 0:
            continue
        old = max(1, sizes[0])
        pct = 100.0 * ref[i] / (sizes[0] + sizes[1])
        cell.setdefault((nearest(old, LENS), nearest(pct, PCTS)), []).append(ks[i])
    print("L\tpct\tpairs\tmedian_K")
    for r, length in enumerate(LENS):
        for c, p in enumerate(PCTS):
            v = cell.get((r, c), [])
            print(f"{length}\t{p:g}\t{len(v)}\t{statistics.median(v) if v else ''}")


if __name__ == "__main__":
    main()
