"""Write a seeded fuzz case file. Usage: gen.py SEED PROFILE COUNT OUT"""
import random
import sys


def indent_of(rng, style):
    if style == 0:
        return 1
    if style == 1:
        return rng.choice([0, 1, 5, 9, 9, 13, 17, 201])
    return rng.choice([0, 0, 1, 2, 9, 9, 9, 17, 25, 33, 41, 201])


def file_of(rng, n, alpha, style):
    ids, table = [], {}
    for _ in range(n):
        i = rng.randrange(alpha)
        # one id keeps one indent, as a real prepared file does
        ids.append((i, table.setdefault(i, indent_of(rng, style))))
    return ids


def mutate(rng, xs, alpha, style, edits):
    out = list(xs)
    for _ in range(edits):
        kind = rng.randrange(4)
        at = rng.randrange(len(out) + 1)
        if kind == 0:
            out.insert(at, (rng.randrange(alpha * 2), indent_of(rng, style)))
        elif kind == 1 and at < len(out):
            del out[at]
        elif kind == 2 and out:
            # move a block: makes sliders and long snakes
            a = rng.randrange(len(out))
            b = min(len(out), a + rng.randint(1, 40))
            block = out[a:b]
            del out[a:b]
            at = rng.randrange(len(out) + 1)
            out[at:at] = block
        elif out:
            out[min(at, len(out) - 1)] = (rng.randrange(alpha * 2), indent_of(rng, style))
    return out


def case(rng, profile):
    minimal, indent = rng.randrange(2), rng.randrange(2)
    style = rng.randrange(3)
    if profile == "small":
        alpha = rng.choice([1, 2, 3, 5])
        a = file_of(rng, rng.randrange(13), alpha, style)
        b = file_of(rng, rng.randrange(13), alpha, style)
    elif profile == "edit":
        alpha = rng.choice([2, 4, 16, 200])
        a = file_of(rng, rng.randint(1, 300), alpha, style)
        b = mutate(rng, a, alpha, style, rng.randint(0, 40))
    elif profile == "slide":
        if rng.randrange(3) == 0:
            # one repeated line: a slider longer than the 100-line limit
            unit = file_of(rng, 1, 1, style)
            a = unit * rng.randint(120, 400)
            b = list(a)
            b[rng.randrange(len(b)):0] = unit * rng.choice([1, 2, 3, rng.randint(101, 150)])
        else:
            unit = file_of(rng, rng.randint(1, 8), 6, style)
            a = unit * rng.randint(2, 40)
            b = mutate(rng, a, 6, style, rng.randint(1, 8))
    elif profile == "big":
        # past 65535 total lines the cost cutoff exceeds 256, so the
        # long-snake exits of xdl_split can run
        minimal, next_id = 0, 0
        a, b = [], []
        while len(a) + len(b) < 70000:
            run = rng.randint(21, 90)
            for _ in range(run):
                r = (next_id, 1)
                next_id += 1
                a.append(r)
                b.append(r)
            for side in (a, b):
                for _ in range(rng.randint(0, 30)):
                    side.append((next_id, 1))
                    next_id += 1
    elif profile == "snake":
        # dense edits between long shared runs: cost passes 256 while
        # snakes longer than 20 lines exist, so the heuristic exits run
        minimal, next_id = 0, 0
        a, b = [], []
        for _ in range(rng.randint(40, 140)):
            run = rng.randint(21, 90)
            for _ in range(run):
                r = (next_id, indent_of(rng, style))
                next_id += 1
                a.append(r)
                b.append(r)
            gap = rng.randint(4, 30)
            for side in (a, b):
                for _ in range(rng.randint(0, gap)):
                    side.append((next_id, indent_of(rng, style)))
                    next_id += 1
    else:  # heur: past the 256-cost trigger
        minimal = rng.choice([0, 0, 0, 1])
        alpha = rng.choice([40, 300, 3000])
        a = file_of(rng, rng.randint(600, 1600), alpha, style)
        b = mutate(rng, a, alpha, style, rng.randint(200, 900))
    return minimal, indent, a, b


def main():
    seed, profile, count, out = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), sys.argv[4]
    rng = random.Random(f"{seed}:{profile}")
    with open(out, "w") as f:
        f.write(f"{count}\n")
        for _ in range(count):
            m, i, a, b = case(rng, profile)
            f.write(f"{m} {i} {len(a)}")
            for r in a:
                f.write(f" {r[0]} {r[1]}")
            f.write(f" {len(b)}")
            for r in b:
                f.write(f" {r[0]} {r[1]}")
            f.write("\n")


main()
