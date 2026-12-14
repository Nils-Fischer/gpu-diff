"""Where the pairs of a real input fall on the grid of build_ladder.py.

Usage: python3 real_cells.py CASES   (with CASES.ref)
Each pair goes to the nearest length (old file, log scale, 100 to 25,600) and
the nearest share of changed lines (changed / lines of both files, log scale);
pairs outside the grid go to its edge. Prints the pair count of every cell.
"""
import math
import sys

LENS = [100, 200, 400, 800, 1600, 3200, 6400, 12800, 25600]
PCTS = [1.0, 2.0, 4.9, 9.8, 19.6, 39.5, 77.4]   # measured share of each column


def nearest(v, grid):
    return min(range(len(grid)), key=lambda i: abs(math.log(v) - math.log(grid[i])))


def main():
    path = sys.argv[1]
    with open(path) as f:
        tok = f.read().split()
    with open(path + ".ref") as f:
        ref = [int(x) for x in f.read().split()]
    cnt = [[0] * len(PCTS) for _ in LENS]
    pos, n_pairs, same, below, above = 1, int(tok[0]), 0, 0, 0
    for i in range(n_pairs):
        pos += 2
        sizes = []
        for _side in range(2):
            n = int(tok[pos])
            sizes.append(n)
            pos += 1 + 2 * n
        if ref[i] == 0:
            same += 1
            continue
        old = max(1, sizes[0])
        below += old < 100
        above += old > 25600
        pct = 100.0 * ref[i] / (sizes[0] + sizes[1])
        cnt[nearest(old, LENS)][nearest(pct, PCTS)] += 1
    print(f"pairs\t{n_pairs}\tidentical\t{same}\told<100\t{below}\told>25600\t{above}")
    print("L\\pct\t" + "\t".join(f"{p:g}" for p in PCTS))
    for r, length in enumerate(LENS):
        print(f"{length}\t" + "\t".join(str(c) for c in cnt[r]))


if __name__ == "__main__":
    main()
