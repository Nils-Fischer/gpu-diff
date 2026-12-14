"""Synthetic twin of a real corpus with many more changes (bun-edit-rw, git-log-rw).

Usage: python3 gen_rewrite.py REAL_CASES OUT_CASES [TARGET] [SEED]

1. Real edits. For every pair of REAL_CASES with at most 400 changed lines,
   the minimal diff (Myers) gives its hunks: a hunk = a run of removed lines
   followed or mixed with a run of added lines. For each hunk we keep the
   number of removed lines and, for each added line, whether its text
   already occurs in the old file (a moved or repeated line such as "}" or a
   blank line) or is new. This is the pool of real hunks.
2. Rewrite. For every pair we keep its old file a (real lines, real size).
   The new file b walks through a: runs of kept lines (geometric length)
   alternate with hunks drawn at random from the pool. A hunk removes its
   number of lines of a and inserts its added lines: an "old" line copies
   the text of a random line of a (so repeated lines come back as often as
   in the file), a "new" line gets a text never seen. The mean run of kept
   lines is set so that about TARGET (default 0.8, like bun-port) of the
   lines change. The edits thus have the size and the kind of the corpus's
   own edits; there are only many more of them. Real edits add more lines
   than they remove (code grows); half of the drawn hunks are mirrored
   (removed and added counts swapped) so that b keeps the size of a and the
   corpus keeps its volume. Since copied lines can match,
   the minimal diff changes a bit fewer lines than TARGET: measure it with
   build/oracle.
"""
import math
import random
import sys

CAP = 400


def read_cases(path):
    with open(path) as f:
        tok = [int(x) for x in f.read().split()]
    pos = 1
    pairs = []
    for _ in range(tok[0]):
        head = (tok[pos], tok[pos + 1])
        pos += 2
        sides = []
        for _side in range(2):
            n = tok[pos]
            pos += 1
            sides.append([(tok[pos + 2 * i], tok[pos + 2 * i + 1]) for i in range(n)])
            pos += 2 * n
        pairs.append((head, sides[0], sides[1]))
    return pairs


def myers_ops(a, b):
    """Minimal edit script as a list of '=', '-', '+' (None if D > CAP)."""
    n, m = len(a), len(b)
    v = {1: 0}
    trace = []
    for d in range(min(CAP, n + m) + 1):
        trace.append(dict(v))
        for k in range(-d, d + 1, 2):
            if k == -d or (k != d and v.get(k - 1, -1) < v.get(k + 1, -1)):
                x = v[k + 1]
            else:
                x = v[k - 1] + 1
            y = x - k
            while x < n and y < m and a[x] == b[y]:
                x += 1
                y += 1
            v[k] = x
            if x >= n and y >= m:
                ops = []
                for dd in range(d, 0, -1):
                    vv = trace[dd]
                    kk = x - y
                    if kk == -dd or (kk != dd and vv.get(kk - 1, -1) < vv.get(kk + 1, -1)):
                        pk = kk + 1
                    else:
                        pk = kk - 1
                    px = vv[pk]
                    py = px - pk
                    ex = px if pk == kk + 1 else px + 1   # x after the edit step
                    while x > ex:                          # the snake after it
                        ops.append('=')
                        x -= 1
                        y -= 1
                    if pk == kk + 1:
                        ops.append('+')
                    else:
                        ops.append('-')
                    x, y = px, py
                ops += ['='] * x
                return ops[::-1]
    return None


def hunks(a, b, ops):
    """Hunks of one pair: (removed count, [True if the added line's text is in a])."""
    in_a = set(a)
    out, rem, add = [], 0, []
    y = 0
    for op in ops + ['=']:
        if op == '=':
            if rem or add:
                out.append((rem, add))
            rem, add = 0, []
            y += 1
        elif op == '-':
            rem += 1
        else:
            add.append(b[y] in in_a)
            y += 1
    return out


def build_pool(pairs):
    """The real hunks of the pairs with at most CAP changes, and the share of
    added lines whose text is already in the old file."""
    pool = []
    for _, a, b in pairs:
        ia, ib = [x for x, _ in a], [x for x, _ in b]
        ops = myers_ops(ia, ib)
        if ops is not None:
            assert ops.count('=') + ops.count('-') == len(ia) and ops.count('=') + ops.count('+') == len(ib)
            pool += hunks(ia, ib, ops)
    old = sum(sum(h[1]) for h in pool) / max(1, sum(len(h[1]) for h in pool))
    return pool, old


def rewrite(pairs, pool, old, target, seed, out):
    """Write OUT: every old file of PAIRS with a new file at about TARGET changed."""
    rng = random.Random(seed)
    rem = sum(h[0] for h in pool) / len(pool)
    add = sum(len(h[1]) for h in pool) / len(pool)
    gap = (rem + add) * (1 - target) / (2 * target)   # mean kept run
    print(f"pool: {len(pool)} real hunks, mean {rem:.2f} removed + {add:.2f} added lines, "
          f"{100 * old:.0f} % of added lines repeat a line of the old file; target {target}, mean kept run {gap:.2f}",
          file=sys.stderr)
    fresh = max([x for _, a, b in pairs for x, _ in a + b] + [0])
    with open(out, "w") as f:
        f.write(f"{len(pairs)}\n")
        for head, a, _ in pairs:
            b, i = [], 0
            while i < len(a):
                # kept run: geometric on 0, 1, 2 ... with mean gap
                k = int(rng.expovariate(math.log(1 + 1 / gap))) if gap > 0 else 0
                b += a[i:i + k]
                i += k
                if i >= len(a):
                    break
                r, adds = rng.choice(pool)
                if rng.random() < 0.5:   # mirrored hunk: as many lines removed
                    r, adds = len(adds), [rng.random() < old for _ in range(r)]  # as added
                ind = a[i][1]
                i += r
                for is_old in adds:
                    if is_old:
                        b.append(a[rng.randrange(len(a))])
                    else:
                        fresh += 1
                        b.append((fresh, ind))
            f.write(f"{head[0]} {head[1]}\n")
            for side in (a, b):
                f.write(f"{len(side)}\n")
                f.write(" ".join(f"{x} {y}" for x, y in side))
                f.write("\n")


def main():
    src, out = sys.argv[1], sys.argv[2]
    target = float(sys.argv[3]) if len(sys.argv) > 3 else 0.8
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    pairs = read_cases(src)
    pool, old = build_pool(pairs)
    rewrite(pairs, pool, old, target, seed, out)


if __name__ == "__main__":
    main()
