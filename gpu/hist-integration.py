"""Compare prepared-record histogram costs with real Git 2.54.0 numstat.
Run: UV_CACHE_DIR=build/uv-cache uv run python gpu/hist-integration.py
"""
from pathlib import Path
import os
import random
import subprocess

root = Path(__file__).resolve().parent.parent
work = root / 'build/hist-integration'
work.mkdir(parents=True, exist_ok=True)
data = Path(os.environ.get('DATA', str(Path.home() / 'gd-data')))
git = Path.home() / 'opt/git/bin/git'
assert subprocess.check_output([str(git), '--version'], text=True).strip() == 'git version 2.54.0'


def records(data):
    parts = data.split(b'\n')
    return [p + b'\n' for p in parts[:-1]] + ([parts[-1]] if parts[-1] else [])


def indent(rec):
    n = 0
    for c in rec:
        if c not in (9, 10, 13, 32):
            return n + 1
        if c == 32:
            n += 1
        elif c == 9:
            n += 8 - n % 8
        if n >= 200:
            return 201
    return 0


def check(a, b, minimal, label):
    ids, tokens = {}, [1, minimal, 1]
    for path in (a, b):
        rs = records(path.read_bytes())
        tokens.append(len(rs))
        for r in rs:
            tokens.extend((ids.setdefault(r, len(ids)), indent(r)))
    case = work / 'one.cases'
    case.write_text(' '.join(map(str, tokens)) + '\n')
    out = subprocess.check_output([str(root / 'build/hist-oracle'), str(case)], text=True).split()
    k = int(out[0])
    deleted = sum(int(out[3 + 4 * j + 2]) for j in range(k))
    added = sum(int(out[3 + 4 * j + 3]) for j in range(k))
    cmd = [str(git), '-c', 'diff.indentHeuristic=true', 'diff', '--no-index', '--histogram',
           '--no-ext-diff', '--no-textconv', '--text', '--numstat']
    if minimal:
        cmd[cmd.index('--histogram'):cmd.index('--histogram')] = ['--minimal']
    p = subprocess.run(cmd + [str(a), str(b)], text=True, capture_output=True)
    assert p.returncode in (0, 1), p.stderr
    fields = p.stdout.split('\t')
    expected = (int(fields[0]), int(fields[1])) if p.stdout else (0, 0)
    assert (added, deleted) == expected, (label, minimal, (added, deleted), expected)


count = 0
for corpus in ('bun-edit', 'bun-port', 'git-log'):
    names = [line.split('\t')[0] for line in (data / corpus / 'pairs.tsv').read_text().splitlines()]
    largest = sorted(names, key=lambda k: sum((data / corpus / side / k).stat().st_size for side in ('a', 'b')), reverse=True)[:8]
    selected = sorted(set(names[:4] + largest + random.Random(24).sample(names, min(12, len(names)))))
    for name in selected:
        for minimal in (0, 1):
            check(data / corpus / 'a' / name, data / corpus / 'b' / name, minimal, f'{corpus}/{name}')
            count += 1
# Repetition over the 64 threshold, no common line, and a rare common anchor.
for kind in ('fallback', 'disjoint', 'rare'):
    a, b = work / 'a', work / 'b'
    if kind == 'disjoint':
        aa, bb = b'a\n' * 100, b'b\n' * 120
    else:
        aa = b'left\n' + b'x\n' * 100 + b'right\n'
        bb = b'other\n' + b'x\n' * 120 + b'end\n'
        if kind == 'rare':
            aa = aa[:60] + b'anchor\n' + aa[60:]
            bb = bb[:70] + b'anchor\n' + bb[70:]
    a.write_bytes(aa); b.write_bytes(bb)
    for minimal in (0, 1):
        check(a, b, minimal, kind)
        count += 1
print(f'Git 2.54.0 histogram numstat: {count} comparisons passed')
