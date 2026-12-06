"""The same K pairs, drawn at random, from inputs that share their old files.

Usage: python3 sample_pairs.py K SEED PREFIX CASES...

For grid/small-tPP (1,871 pairs) and K = 465: the small files with as many
pairs as the large ones, so the two differ only by the length of the files.
The same pairs are drawn from every CASES (the inputs share their old files).
Writes PREFIX<suffix>.cases and its .ref, where <suffix> is what follows the
last '-' in the name of CASES (tPP).
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_rewrite import read_cases  # noqa: E402


def main():
    k, seed, prefix, srcs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4:]
    idx = None
    for src in srcs:
        pairs = read_cases(src)
        with open(src + ".ref") as f:
            ref = f.read().split()
        assert len(ref) == len(pairs), src
        if idx is None:
            idx = sorted(random.Random(seed).sample(range(len(pairs)), k))
        suffix = os.path.basename(src)[:-len(".cases")].rsplit("-", 1)[1]
        path = f"{prefix}{suffix}.cases"
        with open(path, "w") as f:
            f.write(f"{k}\n")
            for i in idx:
                head, a, b = pairs[i]
                f.write(f"{head[0]} {head[1]}\n")
                for side in (a, b):
                    f.write(f"{len(side)}\n" + " ".join(f"{x} {y}" for x, y in side) + "\n")
        with open(path + ".ref", "w") as f:
            f.write("".join(ref[i] + "\n" for i in idx))
        print(f"{path}: {k} pairs", file=sys.stderr)


if __name__ == "__main__":
    main()
