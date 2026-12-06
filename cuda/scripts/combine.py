"""Final 2 x 2 table: per input and tool, the median over every job that ran
the same code on the same node (a00, TITAN RTX), so one disturbed run does
not decide a number.

Usage: python3 combine.py OUT.tsv JOB_TSV...   (each JOB_TSV: input, tool,
threads, median_ms, ...). Tools kept: xdiff, xdiff-1, gpudiff-myers, bpcpu,
gpudiff, lcs-cpu. A file may be listed for some tools only with the form
tool1,tool2:path (e.g. the Myers GPU of a job that ran another version).
"""
import statistics
import sys

TOOLS = ["xdiff", "gpudiff-myers", "bpcpu", "gpudiff", "lcs-cpu", "xdiff-1"]


def main():
    out, specs = sys.argv[1], sys.argv[2:]
    vals = {}
    order = []
    for spec in specs:
        only = None
        if ":" in spec:
            only, spec = spec.split(":", 1)
            only = set(only.split(","))
        with open(spec) as f:
            next(f)
            for line in f:
                p = line.rstrip("\n").split("\t")
                inp, tool, ms = p[0], p[1], p[3]
                if tool not in TOOLS or (only and tool not in only):
                    continue
                if inp not in order:
                    order.append(inp)
                vals.setdefault((inp, tool), []).append(float(ms))
    with open(out, "w") as f:
        f.write("input\t" + "\t".join(TOOLS) + "\truns\n")
        for inp in order:
            row = [inp]
            runs = []
            for t in TOOLS:
                v = vals.get((inp, t), [])
                row.append("%.3f" % statistics.median(v) if v else "")
                runs.append(str(len(v)))
            f.write("\t".join(row) + "\t" + "/".join(runs) + "\n")


if __name__ == "__main__":
    main()
