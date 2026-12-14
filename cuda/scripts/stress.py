"""Random large cases that make the band slide and need wide passes.

Usage: python3 stress.py SEED COUNT OUT
"""
import random
import sys

seed, count, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = random.Random(seed)
lines = [str(count)]
for _ in range(count):
    n = rng.choice([40, 300, 1500, 3000, 6000, 20000])
    alpha = rng.choice([2, 5, 50, 1000, 10**6])
    a = [rng.randrange(alpha) for _ in range(n)]
    b = list(a)
    for _ in range(rng.choice([1, 5, 50, 500, n // 3])):
        k, at = rng.randrange(3), rng.randrange(len(b) + 1)
        if k == 0: b.insert(at, rng.randrange(alpha * 2))
        elif k == 1 and at < len(b): del b[at]
        elif b: b[min(at, len(b) - 1)] = rng.randrange(alpha * 2)
    if rng.random() < 0.5: a, b = b, a
    lines.append("1 0")
    for f in (a, b):
        lines.append(str(len(f))); lines.append(" ".join(f"{x} 0" for x in f))
open(out, "w").write("\n".join(lines) + "\n")
