"""A controlled grid: every file length x every share of changed lines.

Usage: python3 gen_ladder.py REAL_CASES OUT_DIR K SEED LENGTHS PCTS
       (LENGTHS and PCTS comma-separated, e.g. 100,200,400 and 1,2,5)

1. Text. The old files of REAL_CASES are put end to end, in a random order,
   into one stream of real lines. For each length L, K windows of exactly L
   consecutive lines are cut from the stream at random places (without
   overlap when the stream is long enough, else with). Every length draws
   from the same stream, so the lines are of the same kind at every length;
   all K files of a length have the same number of lines.
2. Changes. The K old files of a length are rewritten once per PCT with the
   real hunks of REAL_CASES (gen_rewrite.py: kept runs and hunks, about PCT %
   of the lines changed). Every PCT uses the same old files: from one PCT to
   the next only the changes differ.
Writes OUT_DIR/L<LLLLL>-t<PP>.cases (no .ref: git's counts are computed
afterwards, with build/xdiff).
"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_rewrite import build_pool, read_cases, rewrite  # noqa: E402


def windows(n_stream, length, k, rng):
    """K window starts in a stream of n_stream lines."""
    free = n_stream - k * length
    if free >= 0:   # without overlap: K sorted offsets in the free room
        cuts = sorted(rng.randint(0, free) for _ in range(k))
        return [c + i * length for i, c in enumerate(cuts)], False
    return sorted(rng.randint(0, n_stream - length) for _ in range(k)), True


def main():
    src, out, k, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    lengths = [int(x) for x in sys.argv[5].split(',')]
    pcts = [int(x) for x in sys.argv[6].split(',')]
    pairs = read_cases(src)
    pool, old = build_pool(pairs)
    rng = random.Random(seed)
    order = list(range(len(pairs)))
    rng.shuffle(order)
    stream, head_of = [], []
    for i in order:
        stream += pairs[i][1]
        head_of += [pairs[i][0]] * len(pairs[i][1])
    print(f"stream: {len(stream)} lines from {len(pairs)} old files", file=sys.stderr)
    os.makedirs(out, exist_ok=True)
    for length in lengths:
        starts, overlap = windows(len(stream), length, k, rng)
        base = [(head_of[s], stream[s:s + length], stream[s:s + length]) for s in starts]
        print(f"L={length}: {k} windows{' (with overlap)' if overlap else ''}", file=sys.stderr)
        for pct in pcts:
            rewrite(base, pool, old, pct / 100, seed, os.path.join(out, f"L{length:05d}-t{pct:02d}.cases"))


if __name__ == "__main__":
    main()
