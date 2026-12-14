"""Synthetic inputs for the three sweeps of the proposal.

Usage: python3 gen_sweep.py OUT_DIR [SEED]

Writes OUT_DIR/<sweep>-<value>.cases in the case format of bench/prepare.py:
  size-<lines>      64 pairs, 5% of the lines changed, <lines> lines per file
  density-<pct>     64 pairs of 10,000 lines, <pct>% of the lines changed
  batch-<pairs>     <pairs> pairs of 2,000 lines, 5% changed

A file looks like source code: most lines are unique, some repeat often
(blank lines, braces). Edits are blocks of inserted, deleted or replaced
lines (mean length 4), placed at random, until the changed share is reached.
"""
import os
import random
import sys

COMMON = 40       # ids 0..39 repeat often, like "}" or a blank line
P_COMMON = 0.25


def new_line(rng, fresh):
    if rng.random() < P_COMMON:
        return rng.randrange(COMMON)
    fresh[0] += 1
    return fresh[0]


def make_pair(rng, lines, density):
    fresh = [COMMON]
    a = [new_line(rng, fresh) for _ in range(lines)]
    b = list(a)
    target = int(lines * density)
    changed = 0
    while changed < target:
        size = min(1 + int(rng.expovariate(1 / 3)), target - changed)
        at = rng.randrange(len(b) + 1)
        kind = rng.randrange(3)
        if kind == 0:                       # insert a block
            b[at:at] = [new_line(rng, fresh) for _ in range(size)]
        elif kind == 1 and at < len(b):     # delete a block
            del b[at:at + size]
        else:                               # replace a block
            b[at:at + size] = [new_line(rng, fresh) for _ in range(size)]
            size *= 2
        changed += size
    return a, b


def write(path, pairs):
    with open(path, "w") as f:
        f.write(f"{len(pairs)}\n")
        for a, b in pairs:
            f.write("1 0\n")
            for side in (a, b):
                f.write(f"{len(side)}\n")
                f.write(" ".join(f"{x} 0" for x in side))
                f.write("\n")


def main():
    out = sys.argv[1]
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    os.makedirs(out, exist_ok=True)
    for lines in (100, 1000, 10000, 50000):
        write(f"{out}/size-{lines}.cases", [make_pair(rng, lines, 0.05) for _ in range(64)])
    for pct in (0.1, 1, 5, 20, 50):
        write(f"{out}/density-{pct}.cases", [make_pair(rng, 10000, pct / 100) for _ in range(64)])
    for pairs in (1, 8, 64, 512, 4096):
        write(f"{out}/batch-{pairs}.cases", [make_pair(rng, 2000, 0.05) for _ in range(pairs)])


if __name__ == "__main__":
    main()
