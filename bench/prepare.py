"""Turn file pairs into main.bend case files, and check results against git.

Usage:
  prepare.py cases <pairs_dir> <minimal 0|1> <out>
      One case per line of pairs.tsv, in that order. The indent heuristic is
      on, as in git's default.
  prepare.py order <cases> <ns> <out_cases> <out_order>
      Reorder for a perfect fork tree of 2^k leaves: pad with empty cases and
      split each node into halves of equal leaf count and near-equal work.
      <ns> has one weight per case (core.c's diff time). <out_order> gives
      the source case of each leaf, -1 for a pad.
  prepare.py cost <out> <order> <numstat>
      Compare the cost (changed lines) per pair in <out> (main.bend's output,
      leaf order) with `git diff --no-index --numstat` of the same pairs.

A record is a line with its '\\n', as xdiff splits it, so a last line with no
newline differs from the same line with one. Equal lines get equal ids, like
xdl_classify_record. This is xprepare.c without xdl_trim_ends and
xdl_cleanup_records: main.bend's input is the full files.
"""
import sys

MAX_INDENT = 200


def records(data):
    lines = data.split(b"\n")
    recs = [line + b"\n" for line in lines[:-1]]
    if lines[-1]:
        recs.append(lines[-1])
    return recs


def get_indent(rec):
    """xdiffi.c get_indent, encoded as the case format: 0 blank, c + 1."""
    ret = 0
    for c in rec:
        if c not in (9, 10, 13, 32):
            return ret + 1
        if c == 32:
            ret += 1
        elif c == 9:
            ret += 8 - ret % 8
        if ret >= MAX_INDENT:
            return MAX_INDENT + 1
    return 0


def case(minimal, a, b):
    ids, out = {}, [f"{minimal} 1"]
    for data in (a, b):
        recs = records(data)
        out.append(str(len(recs)))
        out.extend(f"{ids.setdefault(r, len(ids))} {get_indent(r)}" for r in recs)
    return "\n".join(out)


def cases(pairs_dir, minimal, out):
    names = [line.split("\t")[0] for line in open(f"{pairs_dir}/pairs.tsv")]
    with open(out, "w") as f:
        f.write(f"{len(names)}\n")
        for k in names:
            a = open(f"{pairs_dir}/a/{k}", "rb").read()
            b = open(f"{pairs_dir}/b/{k}", "rb").read()
            f.write(case(minimal, a, b) + "\n")


def split_cases(path):
    """The case file as a list of case strings (one token list each)."""
    toks = open(path).read().split()
    res, at = [], 1
    for _ in range(int(toks[0])):
        start = at
        at += 2
        for _ in range(2):
            at += 1 + 2 * int(toks[at])
        res.append(" ".join(toks[start:at]))
    return res


def balance(items, slots):
    """items: (weight, index). Returns `slots` indexes; -1 pads."""
    if slots == 1:
        return [items[0][1] if items else -1]
    halves, sums = ([], []), [0, 0]
    for w, i in sorted(items, reverse=True):
        side = 0 if sums[0] <= sums[1] else 1
        if len(halves[side]) == slots // 2:
            side = 1 - side
        halves[side].append((w, i))
        sums[side] += w
    return balance(halves[0], slots // 2) + balance(halves[1], slots // 2)


def order(cases_path, ns_path, out_cases, out_order):
    cs = split_cases(cases_path)
    ws = [int(x) for x in open(ns_path)]
    slots = 1
    while slots < len(cs):
        slots *= 2
    leaf = balance([(w, i) for i, w in enumerate(ws)], slots)
    with open(out_cases, "w") as f:
        f.write(f"{slots}\n")
        for i in leaf:
            f.write((cs[i] if i >= 0 else "0 1 0 0") + "\n")
    with open(out_order, "w") as f:
        f.write("".join(f"{i}\n" for i in leaf))


def costs(out_path):
    """Per case: (changed lines, ran_out, bad_split)."""
    toks = open(out_path).read().split()
    res, at = [], 0
    while at < len(toks):
        k, ran, bad = int(toks[at]), toks[at + 1], toks[at + 2]
        at += 3
        c = sum(int(toks[at + 4 * j + 2]) + int(toks[at + 4 * j + 3]) for j in range(k))
        at += 4 * k
        res.append((c, ran, bad))
    return res


def cost(out_path, order_path, numstat_path):
    leaf = [int(x) for x in open(order_path)]
    ours = {}
    for i, (c, ran, bad) in zip(leaf, costs(out_path)):
        if i >= 0:
            ours[i] = c
            if ran != "0" or bad != "0":
                print(f"case {i}: ran_out={ran} bad_split={bad}")
    git = {}
    for line in open(numstat_path):
        add, rem, path = line.rstrip("\n").split("\t")
        # "{a => b}/00007" for a directory pair under one parent
        git[int(path.rsplit("/", 1)[1])] = int(add) + int(rem)
    bad = [i for i in ours if ours[i] != git.get(i, 0)]
    print(f"pairs {len(ours)} cost ours {sum(ours.values())} git {sum(git.values())} "
          f"mismatches {len(bad)}")
    for i in bad[:10]:
        print(f"  pair {i:05d}: ours {ours[i]} git {git.get(i, 0)}")
    return 1 if bad else 0


def main():
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == "cases":
        cases(args[0], int(args[1]), args[2])
    elif cmd == "order":
        order(*args)
    elif cmd == "cost":
        sys.exit(cost(*args))
    else:
        sys.exit(__doc__)


main()
