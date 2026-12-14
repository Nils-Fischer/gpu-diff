"""Record measured attempts. Run with UV_CACHE_DIR=build/uv-cache uv run python."""
import argparse
import csv
import math
import statistics
import subprocess
from datetime import datetime
from pathlib import Path

CORPORA = [f'{c}/{m}' for c in ('bun-edit', 'bun-port', 'git-log') for m in ('def', 'min')]
ROOT = Path(__file__).resolve().parent


def table(path):
    return {r[0]: r[1:] for r in csv.reader(path.open(), delimiter='\t')}


def samples(path):
    groups = {}
    for line in path.read_text().splitlines():
        c, run, *values = line.split()
        groups.setdefault(c, []).append(list(map(float, values)))
    if set(groups) != set([*CORPORA, 'fuzz/all']) or any(len(v) != 5 for v in groups.values()):
        raise ValueError('Need five passing runs for each of the seven inputs')
    # Use the median-total sample so the timing split sums to the total.
    return {c: sorted(rows)[len(rows) // 2] for c, rows in groups.items()}


def record(args):
    cpu = table(ROOT / 'lcs-cpu-a06.tsv')
    xdiff = table(ROOT / 'core-a06.tsv')
    gpu = samples(Path(args.raw))
    score = math.exp(statistics.mean(math.log(gpu[c][0] / float(cpu[c][0])) for c in CORPORA))
    score_x = math.exp(statistics.mean(math.log(gpu[c][0] / float(xdiff[c][0])) for c in CORPORA))
    log = ROOT / 'lcs-log-cds2.tsv'
    fields = ['date', 'rev', 'status', 'score', 'xdiff_score', *CORPORA, 'fuzz/all', 'note']
    previous = list(csv.DictReader(log.open(), delimiter='\t')) if log.exists() else []
    # Scores are comparable only after the last change of the CPU baseline.
    start = max((i for i, r in enumerate(previous) if r['status'] == 'baseline'), default=0)
    best = min((float(r['score']) for r in previous[start:] if r['status'] in ('keep', 'baseline')), default=math.inf)
    status = 'baseline' if args.baseline else 'keep' if score < best * .98 else 'drop'
    rev = args.rev or subprocess.check_output(['git', 'rev-parse', '--short', 'HEAD'], text=True).strip()
    if not args.rev and subprocess.call(['git', 'diff', '--quiet', 'HEAD', '--', 'gpu/lcs.mojo', 'gpu/lcs-input.h', 'gpu/lcs-bridge.c']):
        rev += '+'
    with log.open('a') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        if not previous:
            w.writerow(fields)
        w.writerow([datetime.now().isoformat(timespec='seconds'), rev, status, f'{score:.6f}', f'{score_x:.6f}',
                    *(f'{gpu[c][0]:.6f}' for c in [*CORPORA, 'fuzz/all']), args.note])
    print(f'{status}: GPU/C LCS {score:.3f}; GPU/C xdiff {score_x:.3f}')
    for c in CORPORA:
        total, alloc, upload, kernel, download = gpu[c]
        print(f'| {c} | {total:.3f} ({alloc:.3f}/{upload:.3f}/{kernel:.3f}/{download:.3f}) | '
              f'{float(cpu[c][0]):.3f} / {cpu[c][1]} | {float(xdiff[c][0]):.3f} | '
              f'{total / float(cpu[c][0]):.2f} | {total / float(xdiff[c][0]):.2f} |')
    print('fuzz', gpu['fuzz/all'])


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('raw')
    p.add_argument('note')
    p.add_argument('--rev')
    p.add_argument('--baseline', action='store_true')
    record(p.parse_args())
