"""One corpus rewritten at several shares of changed lines (scripts/gen_rewrite.py).

Usage: python3 gen_grid.py REAL_CASES OUT_DIR SEED PCT...

For every PCT, OUT_DIR/tPP.cases holds every old file of REAL_CASES with a new
file where about PCT % of the lines change, made of the corpus's own hunks.
Every pair of one output has the same target, so an output is one point of a
curve "time against changed lines". The pool of real hunks is built once; each
output is what gen_rewrite.py REAL_CASES OUT PCT/100 SEED writes.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_rewrite import build_pool, read_cases, rewrite  # noqa: E402


def main():
    src, out, seed = sys.argv[1], sys.argv[2], int(sys.argv[3])
    pairs = read_cases(src)
    pool, old = build_pool(pairs)
    for pct in sys.argv[4:]:
        rewrite(pairs, pool, old, int(pct) / 100, seed, os.path.join(out, f"t{int(pct):02d}.cases"))


if __name__ == "__main__":
    main()
