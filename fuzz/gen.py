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


def ids_with_indents(rng, indents):
    """Fresh ids with the given indents: one line each, starting at id 10**6."""
    return [(10**6 + j, i) for j, i in enumerate(indents)]


def heurx_case(rng):
    """A small box behind a shared prefix. The prefix makes the file count
    past 65,535 lines, so mxcost is 512 and the heuristics of xdl_split run
    inside the box. The box reuses blocks, so different split points give
    different diffs. Block lengths sit around the snake threshold.
    Dense cases put a forced mismatch between blocks: each snake then has
    exactly its block's length, and cost 257 already has interesting points."""
    dense = rng.randrange(2)
    sizes = rng.choice([[19, 20], [19, 19, 21], [20, 21], [19, 20, 21, 22],
                        [17, 18, 19, 20, 21, 22, 23, 28]])
    lib = []
    next_id = 2_000_000
    for _ in range(rng.randint(3, 40)):
        n = rng.choice(sizes)
        block = [(next_id + j, rng.choice([1, 5, 9])) for j in range(n)]
        next_id += n
        lib.append(block)
    noise = rng.choice([4, 16, 64])
    limit = rng.choice([1, 2, 4, 8])

    def side():
        nonlocal next_id
        if dense:
            next_id += 1
            return [(next_id, 1)]
        return [(rng.randrange(noise), 1) for _ in range(rng.randint(0, limit))]

    # block-level edit rate: r of 8 outcomes change the alignment
    changes = rng.choice([1, 2, 3])
    a, b = [], []
    for _ in range(rng.randint(120, 320)):
        block = lib[rng.randrange(len(lib))]
        a.extend(side())
        b.extend(side())
        r = rng.randrange(8)
        if r >= changes:
            a.extend(block)
            b.extend(block)
        elif r == 0:
            a.extend(block)
        elif r == 1:
            b.extend(block)
        else:
            a.extend(block)
            b.extend(lib[rng.randrange(len(lib))])
    prefix = [(j, 1) for j in range(max(0, 33000 - (len(a) + len(b)) // 2))]
    return prefix + a, prefix + b


def wide_case(rng):
    """One file far longer than the other, so the diagonal scans reach the
    edges of the box. Few shared lines, placed anywhere."""
    alpha = rng.choice([1, 2, 3, 8, 40])
    long, short = rng.randint(20, 500), rng.randint(1, 25)
    a = [(rng.randrange(1000, 1000 + alpha) if rng.randrange(3) else rng.randrange(1000, 100000), 1)
         for _ in range(long)]
    b = [(rng.randrange(1000, 1000 + alpha) if rng.randrange(2) else rng.randrange(100000, 200000), 1)
         for _ in range(short)]
    return (a, b) if rng.randrange(2) else (b, a)


def score_slider(rng, next_id):
    """One pure insertion or deletion that can slide. Returns the lines of
    the shorter file, the block, the insertion point, and the next free id."""
    table = {}
    palette = rng.choice([[0, 0, 1, 1, 5, 9, 13], [1, 5], [0, 1, 5], [1, 5, 9], [0, 1]])
    edge = rng.randrange(3)

    def line():
        nonlocal next_id
        i = rng.randrange(5)
        indent = rng.choice(palette)
        rec = (next_id + i, table.setdefault(i, indent))
        return rec
    block = [line() for _ in range(rng.randint(1, 6))]
    reps = rng.randint(1, 6)
    before = [] if edge == 1 else [line() for _ in range(rng.randint(0, 7))]
    after = [] if edge == 2 else [line() for _ in range(rng.randint(0, 7))]
    body = before + block * reps + after
    return body, block, len(before) + rng.randrange(reps + 1) * len(block), next_id + 5


def score_case(rng):
    """Many sliders in one file, with blank lines and clustered indents, to
    reach exact ties of the indent-heuristic score."""
    a, b, next_id = [], [], 3_000_000
    if rng.randrange(2):
        # one slider alone: it can reach the start or the end of the file
        body, block, at, _ = score_slider(rng, next_id)
        other = body[:at] + block + body[at:]
        return (body, other) if rng.randrange(2) else (other, body)
    for _ in range(rng.randint(1, 30)):
        body, block, at, next_id = score_slider(rng, next_id)
        other = body[:at] + block + body[at:]
        if rng.randrange(2):
            body, other = other, body
        anchor = [(next_id, rng.choice([1, 5]))]
        next_id += 1
        a += anchor + body
        b += anchor + other
    return a, b


def bigslide_case(rng):
    """A group of 102 or more lines that slides past the 100-line limit,
    with the one strictly better split exactly one line beyond the limit."""
    g = rng.randint(102, 140)
    period = [(4_000_000 + j, rng.choice([9, 9, 13, 17])) for j in range(g)]
    slide = rng.randint(101, 150)
    prefix = [(5_000_000 + j, 1) for j in range(rng.randint(1, 5))]
    suffix = [(6_000_000 + j, 1) for j in range(rng.randint(1, 5))]
    # the group ends at the end of the repeat; the low line is at end-101
    # in the file, which is where a mutant limit of 101 can land
    total = g + slide
    low = (total - 101) % g
    period[low] = (period[low][0], 1)
    rep = (period * (total // g + 1))[:total]
    a = prefix + rep + suffix
    b = prefix + rep[g:] + suffix
    if rng.randrange(2):
        a, b = b, a
    return a, b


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
    elif profile == "hx":
        minimal = 0
        a, b = heurx_case(rng)
    elif profile == "wide":
        minimal = rng.choice([0, 0, 1])
        a, b = wide_case(rng)
    elif profile == "score":
        minimal, indent = 0, 1
        a, b = score_case(rng)
    elif profile == "bigslide":
        minimal, indent = 0, 1
        a, b = bigslide_case(rng)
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
