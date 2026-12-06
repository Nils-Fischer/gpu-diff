"""Split a corpus by file length: short pairs and long pairs.

Usage: python3 split_len.py CASES LIMIT OUT_SHORT OUT_LONG

A pair is long when its old file has more than LIMIT lines (so a corpus
and its rewrite, which share their old files, split into the same pairs). The pairs
keep their order and their content; CASES.ref (git's minimal counts) is
split the same way, so no new oracle run is needed.
"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from gen_rewrite import read_cases  # noqa: E402


def main():
    src, limit, out_s, out_l = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
    pairs = read_cases(src)
    with open(src + ".ref") as f:
        ref = f.read().split()
    assert len(ref) == len(pairs), src
    short = [(p, r) for p, r in zip(pairs, ref) if len(p[1]) <= limit]
    long_ = [(p, r) for p, r in zip(pairs, ref) if len(p[1]) > limit]
    for path, part in ((out_s, short), (out_l, long_)):
        with open(path, "w") as f:
            f.write(f"{len(part)}\n")
            for (head, a, b), _ in part:
                f.write(f"{head[0]} {head[1]}\n")
                for side in (a, b):
                    f.write(f"{len(side)}\n" + " ".join(f"{x} {y}" for x, y in side) + "\n")
        with open(path + ".ref", "w") as f:
            f.write("".join(r + "\n" for _, r in part))
        print(f"{path}: {len(part)} pairs", file=sys.stderr)


if __name__ == "__main__":
    main()
