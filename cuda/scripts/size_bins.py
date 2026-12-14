"""Inputs of one file length each: the same number of pairs per length bin.

Usage: python3 size_bins.py K SEED OUT_DIR CASES...

The pairs are put in bins by the length of their old file: up to 250, 500,
1,000, 2,000, 4,000 lines, and more. K pairs are drawn at random from each
bin (the same pairs for every CASES: the inputs share their old files), so
the inputs of one CASES differ only by the length of the files. Writes
OUT_DIR/size-<name>-<bin>.cases and its .ref (cut from CASES.ref), with
<name> the name of CASES and <bin> the upper bound of the bin (max: none).
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_rewrite import read_cases  # noqa: E402

BOUNDS = [250, 500, 1000, 2000, 4000, None]


def main():
    k, seed, out, srcs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4:]
    rng = random.Random(seed)
    chosen = None
    for src in srcs:
        pairs = read_cases(src)
        with open(src + ".ref") as f:
            ref = f.read().split()
        assert len(ref) == len(pairs), src
        if chosen is None:
            lo, chosen = 0, []
            for hi in BOUNDS:
                idx = [i for i, p in enumerate(pairs) if lo < len(p[1]) and (hi is None or len(p[1]) <= hi)]
                assert len(idx) >= k, (hi, len(idx))
                chosen.append((hi, sorted(rng.sample(idx, k))))
                lo = hi
        name = os.path.basename(src)[:-len(".cases")]
        for hi, idx in chosen:
            path = os.path.join(out, f"size-{name}-{'max' if hi is None else f'{hi:04d}'}.cases")
            with open(path, "w") as f:
                f.write(f"{len(idx)}\n")
                for i in idx:
                    head, a, b = pairs[i]
                    f.write(f"{head[0]} {head[1]}\n")
                    for side in (a, b):
                        f.write(f"{len(side)}\n" + " ".join(f"{x} {y}" for x, y in side) + "\n")
            with open(path + ".ref", "w") as f:
                f.write("".join(ref[i] + "\n" for i in idx))
            print(f"{path}: {len(idx)} pairs", file=sys.stderr)


if __name__ == "__main__":
    main()
