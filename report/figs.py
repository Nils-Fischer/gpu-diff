"""Figures and numbers of the report.
Run from report/: python3 figs.py   (reads ../cuda/results)
Old campaign (slides) + the git re-measure (jobs 9740xx): in the old jobs, the
rows of git, myers-cpu and myers-cpu-spin are dropped when a new job has them."""
import csv, glob, math, os, re, statistics, sys, collections, shutil, tempfile
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap, TwoSlopeNorm, LogNorm
sys.path.insert(0, '../cuda/scripts')
import kgrid_table

R = '../cuda/results/'
OLD = [R + f'kgrid-{j}' for j in (951793, 951794, 951795, 951796, 951797, 951798, 951799, 951468, 951469, 951470, 951471, 951473)]
OLD_REAL, OLD_REL = R + 'kgrid-951481', R + 'kgrid-951759'
NEW = sorted(glob.glob(R + 'kgrid-9740??'))
REDO = {'git', 'myers-cpu', 'myers-cpu-spin'}
LENS = [100, 200, 400, 800, 1600, 3200, 6400, 12800, 25600]
PCTS = [1, 2, 5, 10, 20, 40, 80]
KS = [1, 2, 5, 10, 20, 50, 100]
VERS = ['git', 'myers-cpu', 'myers-gpu', 'bp-cpu', 'bp-gpu']
NAME = {'git': 'git', 'myers-cpu': 'Myers CPU', 'myers-gpu': 'Myers GPU', 'bp-cpu': 'BP CPU', 'bp-gpu': 'BP GPU', 'bp-cpu-1': 'BP CPU (1 thread)'}
HUE = {'bp-gpu': '#6d28d9', 'bp-cpu': '#0f766e', 'myers-gpu': '#1e3a8a', 'myers-cpu': '#0284c7', 'git': '#475569', 'bp-cpu-1': '#5eead4'}
FINAL = len(NEW) > 0
tmp = tempfile.mkdtemp()


def filtered(d):
    """copy of d/times.tsv without the re-measured versions (when new jobs exist)"""
    if not FINAL:
        return d
    o = f'{tmp}/{os.path.basename(d)}'
    os.makedirs(o, exist_ok=True)
    with open(f'{d}/times.tsv') as f, open(f'{o}/times.tsv', 'w') as g:
        for i, line in enumerate(f):
            if i == 0 or line.split('\t')[1] not in REDO:
                g.write(line)
    shutil.copy(f'{d}/stats.tsv', o)
    return o


T = kgrid_table.load([filtered(d) for d in OLD] + [d for d in NEW if 'ladder' in open(f'{d}/times.tsv').read()])


def tm(L, p, v, K):
    return T[f'L{L:05d}-t{p:02d}'][(v, K)]


def grid(f):
    return [[f(L, p) for p in PCTS] for L in LENS]


plt.rcParams.update({'font.size': 8, 'font.family': 'serif', 'axes.titlesize': 9})
def save(fig, name):
    fig.savefig(name, metadata={'CreationDate': None})   # no date: the same data give the same bytes


RG = LinearSegmentedColormap.from_list('rg', ['#b91c1c', '#ffffff', '#15803d'])


def fmt2(r):
    return f'{r:.2f}'[1:] if r < 0.995 else f'{r:.1f}' if r < 9.95 else f'{r:.0f}'


def heat(ax, M, title, fmt=fmt2):
    lm = [[math.log10(v) for v in row] for row in M]
    ax.imshow(lm, cmap=RG, norm=TwoSlopeNorm(0, -1.5, 1.5), origin='lower', aspect='auto')
    for i, row in enumerate(M):
        for j, v in enumerate(row):
            ax.text(j, i, fmt(v), ha='center', va='center', fontsize=5.5, color='white' if abs(math.log10(v)) > 0.9 else 'black')
    ax.set_xticks(range(len(PCTS)), [f'{p}' for p in PCTS])
    ax.set_yticks(range(len(LENS)), [f'{L:,}' for L in LENS])
    ax.set_xlabel('Lines changed (%)')
    ax.set_title(title)


# ---- Fig algo: Myers / bit-parallel on the same device, K=1
def heatrow(fname, panels, h=2.7):
    fig, ax = plt.subplots(1, len(panels), figsize=(7.0, h), sharey=True)
    for a, (title, f) in zip(ax, panels):
        heat(a, grid(f), title)
    ax[0].set_ylabel('Lines per file')
    fig.tight_layout()
    save(fig, fname)


heatrow('fig_algo.pdf', [
    ('(a) CPU, $K$=1', lambda L, p: tm(L, p, 'myers-cpu', 1) / tm(L, p, 'bp-cpu', 1)),
    ('(b) CPU, $K$=100', lambda L, p: tm(L, p, 'myers-cpu', 100) / tm(L, p, 'bp-cpu', 100)),
    ('(c) GPU, $K$=1', lambda L, p: tm(L, p, 'myers-gpu', 1) / tm(L, p, 'bp-gpu', 1)),
    ('(d) GPU, $K$=100', lambda L, p: tm(L, p, 'myers-gpu', 100) / tm(L, p, 'bp-gpu', 100))], h=2.15)
# ---- Fig gpu: CPU / GPU for the same algorithm, K=1 and K=100
heatrow('fig_gpu.pdf', [
    ('(a) Myers, $K$=1', lambda L, p: tm(L, p, 'myers-cpu', 1) / tm(L, p, 'myers-gpu', 1)),
    ('(b) Myers, $K$=100', lambda L, p: tm(L, p, 'myers-cpu', 100) / tm(L, p, 'myers-gpu', 100)),
    ('(c) BP, $K$=1', lambda L, p: tm(L, p, 'bp-cpu', 1) / tm(L, p, 'bp-gpu', 1)),
    ('(d) BP, $K$=100', lambda L, p: tm(L, p, 'bp-cpu', 100) / tm(L, p, 'bp-gpu', 100))], h=2.15)

# ---- Fig 3: fastest version at K = 1, 20, 100, with its gain over git
fig, ax = plt.subplots(1, 3, figsize=(7.0, 2.45), sharey=True)
for a, K in zip(ax, (1, 20, 100)):
    vs = [v for v in VERS if not (K == 1 and v == 'myers-cpu')]
    for i, L in enumerate(LENS):
        for j, p in enumerate(PCTS):
            o = sorted(vs, key=lambda v: tm(L, p, v, K))
            best = o[0]
            g = tm(L, p, o[1], K) / tm(L, p, best, K)
            a.add_patch(plt.Rectangle((j - .5, i - .5), 1, 1, color=HUE[best], alpha=0.85, lw=0))
            a.text(j, i, f'{g:.1f}' if g < 9.95 else f'{g:.0f}', ha='center', va='center', fontsize=6, color='white')
    a.set_xlim(-.5, len(PCTS) - .5); a.set_ylim(-.5, len(LENS) - .5)
    a.set_xticks(range(len(PCTS)), [str(p) for p in PCTS]); a.set_yticks(range(len(LENS)), [f'{L:,}' for L in LENS])
    a.set_xlabel('Lines changed (%)'); a.set_title(f'$K$ = {K}')
ax[0].set_ylabel('Lines per file')
h = [plt.Rectangle((0, 0), 1, 1, color=HUE[v]) for v in VERS]
fig.legend(h, [NAME[v] for v in VERS], loc='lower center', ncol=5, frameon=False, bbox_to_anchor=(0.5, -0.02))
fig.tight_layout(rect=(0, 0.07, 1, 1))
save(fig, 'fig_best.pdf')

# ---- Fig gain: speed-up over git of Myers CPU (files in parallel) and of the fastest version
heatrow('fig_gain.pdf', [
    ('(a) Myers CPU, $K$=20', lambda L, p: tm(L, p, 'git', 20) / tm(L, p, 'myers-cpu', 20)),
    ('(b) Myers CPU, $K$=100', lambda L, p: tm(L, p, 'git', 100) / tm(L, p, 'myers-cpu', 100)),
    ('(c) fastest, $K$=1', lambda L, p: tm(L, p, 'git', 1) / min(tm(L, p, v, 1) for v in VERS)),
    ('(d) fastest, $K$=100', lambda L, p: tm(L, p, 'git', 100) / min(tm(L, p, v, 100) for v in VERS))], h=2.15)

# ---- real commits and release diffs
def rows(dirs, pred):
    out = collections.defaultdict(list)
    for d in dirs:
        for r in csv.DictReader(open(f'{d}/times.tsv'), delimiter='\t'):
            if pred(r['input']) and r['runs_ms']:
                out[(r['input'], r['version'])].append(r)
    return out


def keep(d, v):
    return not (FINAL and d in (OLD_REAL, OLD_REL, R + 'kgrid-951467') and v in REDO)


real = {}
for d in [OLD_REAL, R + 'kgrid-951467'] + NEW:
    for r in csv.DictReader(open(f'{d}/times.tsv'), delimiter='\t'):
        if r['input'] == 'real/git-log/min' and r['runs_ms'] and keep(d, r['version']):
            real.setdefault(r['version'], []).extend(float(x) / int(r['operations']) for x in r['runs_ms'].split())
real = {v: statistics.median(x) for v, x in real.items()}
rel = collections.defaultdict(dict)
for d in [OLD_REL] + NEW:
    for r in csv.DictReader(open(f'{d}/times.tsv'), delimiter='\t'):
        if r['input'].startswith('release/') and r['median_ms'] and keep(d, r['version']):
            rel[r['input']][r['version']] = float(r['median_ms'])
sizes = sorted(int(x) for x in open('../cuda/data/commits.sizes').read().split())

ORDER = ['git', 'bp-cpu-1', 'bp-cpu', 'myers-cpu', 'bp-gpu', 'myers-gpu']
cells = {}
for r in csv.DictReader(open('../cuda/results/real_cells_k.tsv'), delimiter='\t'):
    cells[(int(r['L']), min(PCTS, key=lambda q: abs(q - float(r['pct']))))] = int(r['pairs'])
ntot = sum(cells.values())
fig, ax = plt.subplots(1, 2, figsize=(7.0, 2.3), gridspec_kw={'width_ratios': [1, 1.25]})
M = [[100 * cells.get((L, p), 0) / ntot for p in PCTS] for L in LENS]
import numpy as np
Mz = np.ma.masked_where(np.array(M) == 0, np.array(M))
cm = plt.get_cmap('Blues').copy(); cm.set_bad('#f4f5f8')
ax[0].imshow(Mz, cmap=cm, norm=LogNorm(vmin=0.05, vmax=25), origin='lower', aspect='auto')
for i, row in enumerate(M):
    for j, v in enumerate(row):
        ax[0].text(j, i, '0' if v == 0 else '<1' if v < 0.5 else f'{v:.0f}', ha='center', va='center', fontsize=5.5, color='white' if v > 4 else 'black')
ax[0].set_xticks(range(len(PCTS)), [str(p) for p in PCTS]); ax[0].set_yticks(range(len(LENS)), [f'{L:,}' for L in LENS])
ax[0].set_xlabel('Lines changed (%)'); ax[0].set_ylabel('Lines per file')
ax[0].set_title(f'(a) Where the {ntot:,} real files fall (%)')
vv = [v for v in ORDER if v in real]
ax[1].barh(range(len(vv)), [real[v] * len(sizes) for v in vv], color=[HUE[v] for v in vv])
ax[1].set_yticks(range(len(vv)), [NAME[v] for v in vv]); ax[1].invert_yaxis()
ax[1].set_xlabel(f'Total time of the {len(sizes)} commits (ms)')
for i, v in enumerate(vv):
    ax[1].text(real[v] * len(sizes), i, f' {real[v] * len(sizes):.0f}', va='center', fontsize=7)
ax[1].set_xlim(0, max(real[v] for v in vv) * len(sizes) * 1.15)
ax[1].set_title('(b) Time, one diff per commit')
fig.tight_layout()
save(fig, 'fig_real.pdf')
rel_files = {r['input']: int(r['pairs']) for r in csv.DictReader(open(f'{OLD_REL}/stats.tsv'), delimiter='\t')
             if r['input'] in rel}   # number of changed files of each release diff
names = sorted(rel)
RV = ['git', 'myers-cpu', 'bp-cpu-1', 'bp-cpu', 'myers-gpu', 'bp-gpu']
RN = {'git': 'git (1 thread)', 'myers-cpu': 'Myers CPU', 'bp-cpu-1': 'BP CPU, 1 thread', 'bp-cpu': 'BP CPU',
      'myers-gpu': 'Myers GPU', 'bp-gpu': 'BP GPU'}
top = max(rel[n][v] for n in names for v in RV)
fig, ax = plt.subplots(1, len(names), figsize=(7.0, 1.95), sharey=True)
for a, n in zip(ax, names):
    for i, v in enumerate(RV):
        ms = rel[n][v]
        a.barh(i, ms, color='white' if v == 'bp-cpu-1' else HUE[v], edgecolor=HUE[v], linewidth=1.2)
        a.text(ms + top * 0.02, i, f'{ms:.0f} ms' if ms >= 9.5 else f'{ms:.1f} ms', va='center', fontsize=6.5,
               fontweight='bold' if v == 'bp-gpu' else 'normal')
    a.set_xlim(0, top * 1.3); a.set_xticks([])
    for sp in ('top', 'right', 'bottom'):
        a.spines[sp].set_visible(False)
    a.set_title(f"git {n.split('rel-')[1].split('-')[0][:-2]} $\\to$ {n.split('-')[-1][:-2]}, {rel_files[n]:,} files", fontsize=8)
ax[0].set_yticks(range(len(RV)), [RN[v] for v in RV]); ax[0].invert_yaxis()
fig.tight_layout()
save(fig, 'fig_release.pdf')

# ---- numbers
def wins(a, b, K):
    return sum(tm(L, p, a, K) > tm(L, p, b, K) for L in LENS for p in PCTS)


def gain(K):
    g = [tm(L, p, 'git', K) / min(tm(L, p, v, K) for v in VERS) for L in LENS for p in PCTS]
    return statistics.median(g), max(g)


def share(K):
    vs = [v for v in VERS if not (K == 1 and v == 'myers-cpu')]
    c = collections.Counter(min(vs, key=lambda v: tm(L, p, v, K)) for L in LENS for p in PCTS)
    return c


N = {}
N['bpwinsCPUone'] = wins('myers-cpu', 'bp-cpu', 1)
N['gpuwinsBPone'] = wins('bp-cpu', 'bp-gpu', 1)
N['gpuwinsBPhundred'] = wins('bp-cpu', 'bp-gpu', 100)
N['gpuwinsMone'] = wins('myers-cpu', 'myers-gpu', 1)
N['gpuwinsMhundred'] = wins('myers-cpu', 'myers-gpu', 100)
for K, nm in ((1, 'one'), (20, 'twenty'), (100, 'hundred')):
    m, x = gain(K)
    N[f'gainmed{nm}'] = f'{m:.1f}'; N[f'gainmax{nm}'] = f'{x:.0f}'
    c = share(K)
    for v in VERS:
        N[f'best{nm}' + v.replace('-', '')] = c.get(v, 0)
N['gpufloor'] = f"{min(tm(100, p, v, 1) for p in PCTS for v in ('bp-gpu', 'myers-gpu')):.2f}"
for v in real:
    N['real' + v.replace('-', '')] = f'{real[v] * len(sizes):.0f}'
N['ncommits'] = len(sizes); N['nfiles'] = sum(sizes); N['medk'] = sizes[len(sizes) // 2]; N['maxk'] = sizes[-1]
N['ninety'] = sizes[int(0.9 * len(sizes))]
g = [rel[n]['git'] / rel[n]['bp-gpu'] for n in names]
c = [min(rel[n][v] for v in ('bp-cpu', 'bp-cpu-1', 'myers-cpu', 'git')) / rel[n]['bp-gpu'] for n in names]
N['relgitmin'], N['relgitmax'] = f'{min(g):.0f}', f'{max(g):.0f}'
N['relcpumin'], N['relcpumax'] = f'{min(c):.1f}', f'{max(c):.1f}'
N['relbpgpu'] = ', '.join(f"{rel[n]['bp-gpu']:.1f}" for n in names)
N['realtypical'] = f"{100 * sum(c for (L, p), c in cells.items() if L <= 1600 and p <= 5) / ntot:.0f}"
N['reallong'] = f"{100 * sum(c for (L, p), c in cells.items() if L >= 6400) / ntot:.0f}"
N['realmany'] = f"{100 * sum(c for (L, p), c in cells.items() if p >= 20) / ntot:.0f}"
aw = [sum(tm(L, p, 'myers-cpu', K) > tm(L, p, 'bp-cpu', K) for L in LENS for p in PCTS) for K in KS]
ag = [sum(tm(L, p, 'myers-gpu', K) > tm(L, p, 'bp-gpu', K) for L in LENS for p in PCTS) for K in KS]
N['algocpumin'], N['algocpumax'], N['algogpumin'], N['algogpumax'] = min(aw), max(aw), min(ag), max(ag)
mw = [sum(tm(L, p, 'myers-cpu', K) > tm(L, p, 'myers-gpu', K) for L in LENS for p in PCTS) for K in KS]
N['gpuwinsMtwenty'] = mw[KS.index(20)]
N['gpuwinsMfive'] = mw[KS.index(5)]
for K, nm in ((20, 'twenty'), (100, 'hundred')):
    gm = [tm(L, p, 'git', K) / tm(L, p, 'myers-cpu', K) for L in LENS for p in PCTS]
    N[f'mcpugainmed{nm}'] = f'{statistics.median(gm):.1f}'
    N[f'mcpugainmax{nm}'] = f'{max(gm):.0f}'
    N[f'mcpulose{nm}'] = sum(g < 1 for g in gm)
with open('numbers.tex', 'w') as f:
    f.write(f'% generated by figs.py ({"final: git re-measured" if FINAL else "PROVISIONAL: old git numbers"})\n')
    for k, v in N.items():
        f.write(f'\\newcommand{{\\n{re.sub("[^A-Za-z]", "", k.replace("1", "one"))}}}{{{v:,}}}\n' if isinstance(v, int) else f'\\newcommand{{\\n{re.sub("[^A-Za-z]", "", k.replace("1", "one"))}}}{{{v}}}\n')
print('FINAL' if FINAL else 'PROVISIONAL', N)
