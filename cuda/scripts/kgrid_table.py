"""Tables of the batch-size campaign (scripts/kgrid.sh).

Usage: python3 kgrid_table.py RESULT_DIR...   (each with a times.tsv)
Reads every times.tsv; the time of one diff operation is the median total
divided by the number of operations. A cut input (cut/<cell>-kNNN) stands for
its cell. Prints, per K, the best version of each cell and its lead over the
second, then the gain of each version over git.
"""
import collections
import csv
import re
import sys

VERS = ['git', 'myers-cpu', 'myers-gpu', 'bp-cpu', 'bp-gpu']
SHORT = {'git': 'git', 'myers-cpu': 'MC', 'myers-gpu': 'MG', 'bp-cpu': 'BC', 'bp-gpu': 'BG'}


def load(dirs):
    """{cell: {(version, K): ms per operation}}; git copied to every K
    (it does not depend on K: one thread, files one after another)."""
    t = collections.defaultdict(dict)
    for d in dirs:
        with open(f'{d}/times.tsv') as f:
            for r in csv.DictReader(f, delimiter='\t'):
                if not r['median_ms']:
                    continue
                cell = re.sub(r'^(ladder|cut)/', '', r['input'])
                cell = re.sub(r'-k\d+$', '', cell)
                t[cell][(r['version'], int(r['K']))] = float(r['median_ms']) / int(r['operations'])
    for cell, m in t.items():
        if ('git', 1) in m:
            per_file = m[('git', 1)]
            for k in {k for _, k in m}:
                m[('git', k)] = per_file * k
        if ('git', 1) in m:
            m[('myers-cpu', 1)] = m[('git', 1)]
    return t


def main():
    t = load(sys.argv[1:])
    cells = sorted(t)
    ks = sorted({k for m in t.values() for _, k in m})
    for k in ks:
        print(f'\nK = {k}: best (lead over the second); time of one operation in ms')
        for c in cells:
            row = sorted((t[c][(v, k)], v) for v in VERS if (v, k) in t[c])
            if len(row) < 2:
                continue
            (a, va), (b, _) = row[0], row[1]
            gains = ' '.join(f'{SHORT[v]} {t[c][("git", k)] / t[c][(v, k)]:6.2f}'
                             for v in VERS[1:] if (v, k) in t[c] and ('git', k) in t[c])
            print(f'  {c:12s} {SHORT[va]:3s} x{b / a:5.2f}  {a:10.3f} ms   gain over git: {gains}')


if __name__ == '__main__':
    main()
