"""The first K pairs of an input, for the batch-size measurement.

Usage: python3 batch_cut.py OUT_DIR K CASES...
Writes OUT_DIR/<name>-k<KKK>.cases and its .ref (the first K counts of CASES.ref).
"""
import os
import sys


def main():
    out, k, srcs = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
    os.makedirs(out, exist_ok=True)
    for src in srcs:
        with open(src) as f:
            tok = f.read().split()
        pos = 1
        for _ in range(k):
            pos += 2
            for _side in range(2):
                pos += 1 + 2 * int(tok[pos])
        name = os.path.basename(src)[:-len(".cases")]
        dst = f"{out}/{name}-k{k:03d}.cases"
        with open(dst, "w") as f:
            f.write(" ".join([str(k)] + tok[1:pos]) + "\n")
        with open(src + ".ref") as f:
            ref = f.read().split()
        with open(dst + ".ref", "w") as f:
            f.write("\n".join(ref[:k]) + "\n")


if __name__ == "__main__":
    main()
