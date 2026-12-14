"""Turn file pairs into case files.

Usage:
  prepare.py cases <pairs_dir> <minimal 0|1> <out>
      One case per line of pairs.tsv, in that order. The indent heuristic is
      on, as in git's default.

A record is a line with its '\\n', as xdiff splits it, so a last line with no
newline differs from the same line with one. Equal lines get equal ids, like
xdl_classify_record. This is xprepare.c without xdl_trim_ends and
xdl_cleanup_records: each version does those itself.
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


def main():
    cmd, args = sys.argv[1], sys.argv[2:]
    if cmd == "cases":
        cases(args[0], int(args[1]), args[2])
    else:
        sys.exit(__doc__)


main()
