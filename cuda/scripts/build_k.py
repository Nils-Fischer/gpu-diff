"""Evaluation slides of the batch-size campaign (scripts/kgrid.sh).
Usage: python3 build_k.py frames GIF_DIR RESULT_DIR...      GIF frames + tables
       python3 build_k.py slides PROJECT_DIR BLOBS.json RESULT_DIR...   slide files
(BLOBS.json: {"<sid>": "/_blob/<id>"} of the assembled GIFs)

Cell = 200 pairs of one file length x one share of changed lines (ladder/).
K = files per diff operation:
the pairs of a cell are cut into consecutive operations of K files, done one
after another. Time = one operation (median total / operations).
Writes the map GIF frames to GIF_DIR/frames-<sid>/ (+ <sid>.timing, read by
assemble_gif.py) and prints the tables they show."""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kgrid_table  # noqa: E402

mode, place, dirs = sys.argv[1], sys.argv[2], sys.argv[3:]
if mode == 'slides':
    blobs_file, dirs = dirs[0], dirs[1:]
gifdir = proj = place
T = kgrid_table.load(dirs)
LENS = [100, 200, 400, 800, 1600, 3200, 6400, 12800, 25600]
PCTS = [1, 2, 5, 10, 20, 40, 80]
KS = [1, 2, 5, 10, 20, 50, 100]
KM = KS[-1]   # largest K: 2 operations of 100 files per cell
VERS = ['git', 'myers-cpu', 'myers-gpu', 'bp-cpu', 'bp-gpu']
NAME = {'git': 'git', 'myers-cpu': 'Myers CPU', 'myers-gpu': 'Myers GPU', 'bp-cpu': 'Bit-parallel CPU', 'bp-gpu': 'Bit-parallel GPU'}
HUE = {'bp-gpu': '#6d28d9', 'bp-cpu': '#0f766e', 'myers-gpu': '#1e3a8a', 'myers-cpu': '#0284c7', 'git': '#475569'}
GREEN, RED = '#15803d', '#b91c1c'
TOPLEAD = 5.0
CHAP = '4 – RESULTS'


def cell(L, p):
    return T[f'L{L:05d}-t{p:02d}']


def tm(L, p, v, K):
    return cell(L, p)[(v, K)]


def mix(hexcol, a):
    c = [int(hexcol[i:i + 2], 16) for i in (1, 3, 5)]
    return '#' + ''.join(f'{round(255 + (x - 255) * a):02x}' for x in c)


def blend(c0, c1, f):
    a = [int(c0[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
    return '#' + ''.join(f'{round(x + (y - x) * f):02x}' for x, y in zip(a, b))


def fx(r):
    if r < 0.095:
        return f'{r:.2f}×'
    return f'{r:.1f}×' if r < 9.95 else f'{r:.0f}×'


def lfmt(v):
    return f'{v:,}'


# ---------- cells: [r][c] = (fill, text colour, text) ----------
def ratio_cells(slow, fast, K):
    """slow / fast: green where `fast` wins, red where it loses; deeper = larger gap."""
    rows = []
    for L in LENS:
        row = []
        for p in PCTS:
            r = tm(L, p, slow, K) / tm(L, p, fast, K)
            a = 0.12 + 0.88 * min(1, abs(math.log10(r)))
            row.append((mix(GREEN if r >= 1 else RED, a), '#ffffff' if a > 0.55 else '#000000', fx(r)))
        rows.append(row)
    return rows


def best_cells(vers, K):
    if K == 1:   # Myers CPU on one operation of one file is git itself
        vers = [v for v in vers if v != 'myers-cpu']
    rows, win = [], []
    for L in LENS:
        row, wr = [], []
        for p in PCTS:
            o = sorted(vers, key=lambda v: tm(L, p, v, K))
            r = tm(L, p, o[1], K) / tm(L, p, o[0], K)
            a = 0.3 + 0.7 * min(1, math.log(r) / math.log(TOPLEAD))
            row.append((mix(HUE[o[0]], a), '#ffffff' if a > 0.5 else '#000000', fx(r)))
            wr.append((o[0], r))
        rows.append(row)
        win.append(wr)
    return rows, win


# ---------- one map ----------
def grid_svg(x0, y0, title, cells, CW, CH, fs=20):
    nr, nc = len(LENS), len(PCTS)
    o = [f'<text x="{x0 + nc * CW / 2}" y="{y0 - 18}" text-anchor="middle" font-size="28" font-weight="700" fill="#000">{title}</text>'] if title else []
    for r in range(nr):
        y = y0 + (nr - 1 - r) * CH
        for c in range(nc):
            fill, tc, txt = cells[r][c]
            x = x0 + c * CW
            o.append(f'<rect x="{x}" y="{y}" width="{CW}" height="{CH}" fill="{fill}" stroke="#ffffff" stroke-width="3"/>')
            o.append(f'<text x="{x + CW / 2}" y="{y + CH / 2 + fs * 0.36:.0f}" text-anchor="middle" font-size="{fs}" font-weight="700" fill="{tc}">{txt}</text>')
        o.append(f'<text x="{x0 - 12}" y="{y + CH / 2 + 8}" text-anchor="end" font-size="22" fill="#5f6473">{lfmt(LENS[r])}</text>')
    for c, p in enumerate(PCTS):
        o.append(f'<text x="{x0 + c * CW + CW / 2}" y="{y0 + nr * CH + 30}" text-anchor="middle" font-size="22" fill="#5f6473">{p} %</text>')
    o.append(f'<text x="{x0 + nc * CW / 2}" y="{y0 + nr * CH + 66}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines changed</text>')
    o.append(f'<text transform="translate({x0 - 100} {y0 + nr * CH / 2}) rotate(-90)" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines per file</text>')
    return '\n'.join(o)


def mix_cells(c0, c1, f):
    return [[(blend(a[0], b[0], f), (b if f > 0.5 else a)[1], (b if f > 0.5 else a)[2]) for a, b in zip(r0, r1)] for r0, r1 in zip(c0, c1)]


# ---------- GIF frames: the slide window (128, 270) .. (1792, 950) ----------
W, H, OX, OY = 1664, 680, 128, 270
MORPH, NB = 45, 8


def ease(f):
    return f * f * (3 - 2 * f)


def k_indicator(a, b, f, x=1620, y=400):
    IH = 52
    o = [f'<text x="{x}" y="{y - 26}" font-size="26" font-weight="700" fill="#000">Files per diff</text>',
         f'<rect x="{x}" y="{y + (a + (b - a) * f) * IH:.1f}" width="150" height="{IH - 8}" rx="6" fill="#d6e8f5"/>']
    cur = b if f > 0.5 else a
    for j, K in enumerate(KS):
        on = j == cur
        o.append(f'<text x="{x + 20}" y="{y + j * IH + 31}" font-size="26" font-weight="{700 if on else 400}" fill="{"#156082" if on else "#5f6473"}"><tspan font-style="italic">K</tspan> = {K}</text>')
    return '\n'.join(o)


def page(svg):
    return f'''<!doctype html><html><head><meta charset="utf-8"><link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;600;700&display=swap" rel="stylesheet">
<style>html,body{{margin:0;background:#fff}}svg text{{font-family:Inter}}</style></head><body>
<svg viewBox="{OX} {OY} {W} {H}" width="{W}" height="{H}" xmlns="http://www.w3.org/2000/svg">{svg}</svg></body></html>'''


def map_gif(sid, panels, extra="", hold=1300, last=2200, nm=8, CW=80, CH=44, Y0=400):
    """panels: [(x0, title, cells_of_K)], maps side by side; one step per K."""
    d = f'{gifdir}/frames-{sid}'
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d):
        os.remove(f'{d}/{f}')
    cache = {(i, j): fn(K) for i, (_, _, fn) in enumerate(panels) for j, K in enumerate(KS)}
    seq = []
    for j in range(len(KS)):
        seq.append((j, j, 0.0, last if j == len(KS) - 1 else hold))
        if j + 1 < len(KS):
            seq += [(j, j + 1, ease(k / nm), MORPH) for k in range(1, nm)]
    for n, (a, b, f, ms) in enumerate(seq):
        o = [extra]
        for i, (x0, title, _) in enumerate(panels):
            o.append(grid_svg(x0, Y0, title, mix_cells(cache[(i, a)], cache[(i, b)], f), CW, CH))
        o.append(k_indicator(a, b, f))
        open(f'{d}/f{n:03d}.html', 'w').write(page('\n'.join(o)))
    open(f'{gifdir}/{sid}.timing', 'w').write('\n'.join(str(s[3]) for s in seq) + f'\nblend {NB}\n')
    print(sid, len(seq), 'frames')


def ratio_legend(y, left, right, x=300):
    o = []
    for i, a in enumerate((1.0, 0.55, 0.12)):
        o.append(f'<rect x="{x + i * 22}" y="{y - 14}" width="22" height="28" fill="{mix(RED, a)}"/>')
    for i, a in enumerate((0.12, 0.55, 1.0)):
        o.append(f'<rect x="{x + 66 + i * 22}" y="{y - 14}" width="22" height="28" fill="{mix(GREEN, a)}"/>')
    o.append(f'<text x="{x + 150}" y="{y + 9}" font-size="24" fill="#000">cell = time of {left} ÷ time of {right}: <tspan font-weight="700" fill="{GREEN}">green</tspan> = {right} faster, <tspan font-weight="700" fill="{RED}">red</tspan> = slower</text>')
    return '\n'.join(o)


def best_legend(y, keys, x=250):
    o = []
    for k in keys:
        for i, a in enumerate((0.3, 0.65, 1.0)):
            o.append(f'<rect x="{x + i * 18}" y="{y - 14}" width="18" height="28" fill="{mix(HUE[k], a)}"/>')
        o.append(f'<text x="{x + 66}" y="{y + 9}" font-size="24" font-weight="600" fill="#000">{NAME[k]}</text>')
        x += 66 + 14 * len(NAME[k]) + 50
    return '\n'.join(o)


def table(label, f, fmt):
    print(f'\n{label}')
    print('        ' + ''.join(f'{p:>8d}%' for p in PCTS))
    for L in reversed(LENS):
        print(f'{L:7d} ' + ''.join(f'{fmt(f(L, p)):>9s}' for p in PCTS))



# ---------- curves at K = 1: the time of a one-file diff ----------
CURVES = [('git', True), ('myers-gpu', False), ('bp-cpu', True), ('bp-gpu', False)]   # (version, CPU: dashed)
YLO = 0.0001   # ms; YHI: the next power of 10 above the slowest one-file time
PX, PY, PW, PH = 330, 400, 1000, 450
STATS = {}
for d in dirs:
    with open(f'{d}/stats.tsv') as f:
        for line in f.read().split('\n')[1:]:
            x = line.split('\t')
            if len(x) > 5 and x[0] != 'input':
                STATS[x[0].split('/')[-1]] = float(x[5])


def colpct(p):
    v = [STATS[k] for k in STATS if k.endswith(f'-t{p:02d}') or f'-t{p:02d}-k' in k]
    return sum(v) / len(v)


def lg(v):
    return math.log10(v)


def ytick(v):
    if v < 1:
        return f'{v * 1000:g} µs'
    return f'{v:g} ms' if v < 1000 else f'{v / 1000:g} s'


def curve_legend(x, y):
    o = []
    for i, (v, cpu) in enumerate(CURVES):
        xx = x + i * 360
        col = HUE[v]
        dash = ' stroke-dasharray="12 8"' if cpu else ''
        o.append(f'<line x1="{xx}" y1="{y}" x2="{xx + 60}" y2="{y}" stroke="{col}" stroke-width="4"{dash}/>')
        o.append(f'<circle cx="{xx + 30}" cy="{y}" r="8" fill="{"#ffffff" if cpu else col}" stroke="{col}" stroke-width="4"/>')
        o.append(f'<text x="{xx + 76}" y="{y + 9}" font-size="26" font-weight="600" fill="#000">{NAME[v]}</text>')
    return '\n'.join(o)


def curve_frame(steps, a, b, f, step_title, xdom, xticks, xfmt, xlabel):
    def X(v):
        return PX + (lg(v) - lg(xdom[0])) / (lg(xdom[1]) - lg(xdom[0])) * PW

    def Y(v):
        return PY + PH - (lg(v) - lg(YLO)) / (lg(YHI) - lg(YLO)) * PH

    def mixlog(u, v):
        return math.exp(math.log(u) * (1 - f) + math.log(v) * f)
    o = [curve_legend(250, 296),
         f'<text x="{PX + PW / 2}" y="{PY - 24}" text-anchor="middle" font-size="30" font-weight="700" fill="#000">{steps[b if f > 0.5 else a][0]}</text>']
    d = YLO
    while d <= YHI * 1.001:
        o.append(f'<line x1="{PX}" y1="{Y(d):.1f}" x2="{PX + PW}" y2="{Y(d):.1f}" stroke="{"#5f6473" if d == YLO else "#e3e6f0"}" stroke-width="2"/>')
        o.append(f'<text x="{PX - 12}" y="{Y(d) + 8:.1f}" text-anchor="end" font-size="24" fill="#5f6473">{ytick(d)}</text>')
        d *= 10
    o.append(f'<text transform="translate({PX - 150} {PY + PH / 2}) rotate(-90)" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Time of one file (log scale)</text>')
    for tk in xticks:
        o.append(f'<line x1="{X(tk):.1f}" y1="{PY + PH}" x2="{X(tk):.1f}" y2="{PY + PH + 10}" stroke="#5f6473" stroke-width="2"/>')
        o.append(f'<text x="{X(tk):.1f}" y="{PY + PH + 40}" text-anchor="middle" font-size="24" fill="#5f6473">{xfmt(tk)}</text>')
    o.append(f'<text x="{PX + PW / 2}" y="{PY + PH + 82}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">{xlabel}</text>')
    for v, cpu in CURVES:
        col = HUE[v]
        pts = [(mixlog(x0, x1), mixlog(y0, y1)) for (x0, y0), (x1, y1) in zip(steps[a][1][v], steps[b][1][v])]
        dash = ' stroke-dasharray="12 8"' if cpu else ''
        o.append(f'<polyline points="{" ".join(f"{X(x):.1f},{Y(y):.1f}" for x, y in pts)}" fill="none" stroke="{col}" stroke-width="4"{dash}/>')
        for x, y in pts:
            o.append(f'<circle cx="{X(x):.1f}" cy="{Y(y):.1f}" r="8" fill="{"#ffffff" if cpu else col}" stroke="{col}" stroke-width="4"/>')
    IX, IY, IH = 1500, PY - 4, 44
    o.append(f'<text x="{IX}" y="{IY - 24}" font-size="26" font-weight="700" fill="#000">{step_title}</text>')
    o.append(f'<rect x="{IX}" y="{IY + (a + (b - a) * f) * IH:.1f}" width="230" height="{IH - 8}" rx="6" fill="#d6e8f5"/>')
    cur = b if f > 0.5 else a
    for j in range(len(steps)):
        on = j == cur
        o.append(f'<text x="{IX + 16}" y="{IY + j * IH + 27}" font-size="24" font-weight="{700 if on else 400}" fill="{"#156082" if on else "#5f6473"}">{steps[j][2]}</text>')
    return page('\n'.join(o))


def curve_gif(sid, steps, hold, last, nm, *args):
    global YHI
    YHI = 10 ** math.ceil(lg(max(y for st in steps for ser in st[1].values() for _, y in ser)))
    d = f'{gifdir}/frames-{sid}'
    os.makedirs(d, exist_ok=True)
    for f in os.listdir(d):
        os.remove(f'{d}/{f}')
    seq = []
    for i in range(len(steps)):
        seq.append((i, i, 0.0, last if i == len(steps) - 1 else hold))
        if i + 1 < len(steps):
            seq += [(i, i + 1, ease(k / nm), MORPH) for k in range(1, nm)]
    for n, (a, b, f, ms) in enumerate(seq):
        open(f'{d}/f{n:03d}.html', 'w').write(curve_frame(steps, a, b, f, *args))
    open(f'{gifdir}/{sid}.timing', 'w').write('\n'.join(str(x[3]) for x in seq) + f'\nblend {NB}\n')
    print(sid, len(seq), 'frames')


def by_pct(L):
    return (f'Files of {L:,} lines', {v: [(STATS[f'L{L:05d}-t{p:02d}' if f'L{L:05d}-t{p:02d}' in STATS else [k for k in STATS if k.startswith(f'L{L:05d}-t{p:02d}')][0]], tm(L, p, v, 1)) for p in PCTS] for v, _ in CURVES}, f'{L:,} lines')


def by_len(p):
    return (f'About {colpct(p):.0f} % of the lines changed', {v: [(L, tm(L, p, v, 1)) for L in LENS] for v, _ in CURVES}, f'{p} %')


# ---------- the map GIFs ----------
WINNERS = [v for v in VERS if any(w == v for K in KS for row in best_cells(VERS, K)[1] for w, _ in row)]
XL2, XR2 = 300, 1010


def frames():
    only = os.environ.get('ONLY_GIF', '').split()
    if only:   # rebuild only these GIFs' frames
        global curve_gif, map_gif
        cg, mg = curve_gif, map_gif
        curve_gif = lambda sid, *a, **k: cg(sid, *a, **k) if sid in only else None
        map_gif = lambda sid, *a, **k: mg(sid, *a, **k) if sid in only else None
    curve_gif('changes', [by_pct(L) for L in LENS], 420, 1200, 7, 'Lines per file', (0.7, 100), [1, 2, 5, 10, 20, 50, 100], lambda v: f'{v:g} %', 'Lines changed (log scale)')
    curve_gif('sizes', [by_len(p) for p in PCTS], 380, 1000, 6, 'Lines changed', (70, 40000), [100, 400, 1600, 6400, 25600], lfmt, 'Lines per file (log scale)')
    map_gif('gpuwin', [(XL2, 'Myers: CPU ÷ GPU', lambda K: ratio_cells('myers-cpu', 'myers-gpu', K)),
                       (XR2, 'Bit-parallel: CPU ÷ GPU', lambda K: ratio_cells('bp-cpu', 'bp-gpu', K))],
            ratio_legend(296, 'the CPU version', 'the GPU', x=250))
    map_gif('algo', [(XL2, 'On the CPU: Myers ÷ bit-parallel', lambda K: ratio_cells('myers-cpu', 'bp-cpu', K)),
                     (XR2, 'On the GPU: Myers ÷ bit-parallel', lambda K: ratio_cells('myers-gpu', 'bp-gpu', K))],
            ratio_legend(296, 'Myers', 'bit-parallel', x=250))
    map_gif('gain', [(XL2, 'Myers CPU, files in parallel', lambda K: ratio_cells('git', 'myers-cpu', K)),
                     (XR2, 'The fastest version', lambda K: gain_cells(K))],
            ratio_legend(296, 'git', 'the version', x=250))
    map_gif('choose', [(560, '', lambda K: best_cells(VERS, K)[0])],
            best_legend(296, WINNERS, x=200), CW=110, CH=50, Y0=360)


def gain_cells(K):
    rows = []
    for L in LENS:
        row = []
        for p in PCTS:
            r = tm(L, p, 'git', K) / min(tm(L, p, v, K) for v in VERS)
            a = 0.12 + 0.88 * min(1, abs(math.log10(r)))
            row.append((mix(GREEN if r >= 1 else RED, a), '#ffffff' if a > 0.55 else '#000000', fx(r)))
        rows.append(row)
    return rows


# ---------- slide files ----------
def write(sid, title, lead, body, notes, chap=CHAP):
    open(f'{proj}/slides/{sid}.html', 'w').write(f"""<section id="{sid}" class="content">
<p class="chapter">{chap}</p>
<p class="title">{title}</p>
{f'<p class="ginfo" style="left:128px; top:214px; width:1664px;">{lead}</p>' + chr(10) if lead else ''}{body}<div class="pageno"></div>
<aside>{notes}</aside>
</section>
""")


def gif_img(sid, alt, h=680, top=270):
    return (f'<img src="{BLOBS[sid]}" alt="{alt}" style="position:absolute; left:128px; top:{top}px; '
            f'width:1664px; height:{h}px; object-fit:contain;">\n')


def concl(lines):
    """the conclusions under a chart, one click each: [(claim, why)]"""
    o = ''.join(f'<p class="concl fragment" data-fragment-index="{n + 1}"><b>{a}</b> {b}</p>\n' for n, (a, b) in enumerate(lines))
    return f'<div class="concls">\n{o}</div>\n'


MAPH = 520   # map GIF height when conclusions sit under it


def hk(t):
    """a condition of the grid (file length, share of changes, K), highlighted"""
    return f'<span style="color:#016bb4">{t}</span>'


def ana(cols, shared=None, top=780, idx=None):
    """the analysis under the maps, all on one click (idx None: shown from the start):
    per map [(claim, why)], placed under it; shared: (claim, why) for both maps, centred below."""
    fr = f' fragment" data-fragment-index="{idx}' if idx is not None else ''
    o = ''
    for left, width, lines in cols:
        o += (f'<div class="cside" style="left:{left}px; top:{top}px; width:{width}px;">\n'
              + ''.join(f'<p class="claim{fr}">{a}</p>\n' + (f'<p class="why{fr}">{b}</p>\n' if b else '') for a, b in lines)
              + '</div>\n')
    if shared:
        a, b = shared
        o += (f'<div class="cside" style="left:220px; top:960px; width:1365px;">\n'
              f'<p class="claim{fr}" style="text-align:center;">{a}'
              + (f' <span style="font-weight:400">{b}</span>' if b else '') + '</p>\n</div>\n')
    return o


ZC = {'r': '#b91c1c', 'g': '#15803d', 'o': '#c2410c', 'n': '#5f6473'}


def zones(left, width, formula, tiles, kline, top=728):
    """complexity analysis under one map: the ratio of the two costs, then its limit in the
    four corners of the map (tiles in map order: long-few, long-many, short-few, short-many,
    each (colour key, zone, limit and winner)), then what K changes."""
    t = ''.join(f'<div style="border:3px solid {ZC[k]}; padding:4px 10px; font-size:20px; line-height:1.3;">'
                f'<b style="color:{ZC[k]}">{z}</b><br>{w}</div>' for k, z, w in tiles)
    return (f'<div class="cside" style="left:{left}px; top:{top}px; width:{width}px; gap:8px;">\n'
            f'<p class="claim" style="font-size:24px;">{formula}</p>\n'
            f'<div style="display:grid; grid-template-columns:1fr 1fr; gap:6px;">{t}</div>\n'
            f'<p class="why" style="font-size:20px;">{kline}</p>\n</div>\n')


def trends(left, width, rows, top=730, idx=None, center=False):
    """the big trends under a chart. rows: [(where -> who wins, [(cause tag, short why), ...])];
    the claim in black on its own line, then each cause tag at the start of its own line."""
    fr = f' fragment" data-fragment-index="{idx}' if idx is not None else ''
    chip = ('<span style="display:inline-block; border:2px solid #016bb4; color:#016bb4; font-size:15px; font-weight:700; '
            'letter-spacing:0.06em; line-height:1; padding:3px 6px; margin-right:8px; vertical-align:2px;">{}</span>')
    o = ''
    for a, causes in rows:
        o += (f'<div class="{fr}" style="display:flex; flex-direction:column; gap:2px;{" text-align:center;" if center else ""}">'
              f'<p class="claim" style="font-size:22px; margin:0;">{a}</p>'
              + ''.join(f'<p class="why" style="font-size:20px; margin:0;">{chip.format(t) if t else ""}{w}</p>' for t, w in causes)
              + '</div>\n')
    return f'<div class="cside" style="left:{left}px; top:{top}px; width:{width}px; gap:12px;">\n{o}</div>\n'



LCOL, RCOL = (320, 570), (905, 570)
BPWHY = 'With many changes the band is the whole table, and the GPU computes wide bands slowly: they take almost all its time.'   # under the right map


def cells_of(f):
    return [f(L, p) for L in LENS for p in PCTS]


def r_(a, b, K):
    return cells_of(lambda L, p: tm(L, p, a, K) / tm(L, p, b, K))


def say_ms(v):
    """a time, as said aloud"""
    if v < 0.1:
        return f'{v * 1000:.1f} microseconds'
    if v < 10:
        return f'{v:.2f} milliseconds'
    if v < 1000:
        return f'{v:.0f} milliseconds'
    return f'{v / 1000:.1f} seconds'


SPOKEN = {'git': 'git', 'myers-cpu': 'Myers on the CPU', 'myers-gpu': 'Myers on the GPU', 'bp-cpu': 'bit-parallel on the CPU',
          'bp-gpu': 'bit-parallel on the GPU', 'bp-cpu-1': 'bit-parallel on the CPU with one thread'}


def npairs(L, p):
    return 200


def data_slide():
    """The test dataset, built click by click: one block of pairs, cut by length, then by share of
    changed lines, 200 pairs per cell, 200 / K diffs of K files, and the layers of K behind."""
    x0, y0, cw, ch = 330, 450, 76, 44
    nr, nc = len(LENS), len(PCTS)
    gw, gh = nc * cw, nr * ch
    dx = dy = 20
    def svg(cls, label, items, idx=None):
        f = f' data-fragment-index="{idx}"' if idx is not None else ''
        return (f'<svg class="garrows{cls}"{f} viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="{label}">\n'
                + '\n'.join(items) + '\n</svg>\n')
    # layers of K behind the front grid (painted first, shown at click 5)
    lay = []
    for n in range(len(KS) - 1, 0, -1):
        x, y = x0 + n * dx, y0 - n * dy
        lay.append(f'<rect x="{x}" y="{y}" width="{gw}" height="{gh}" fill="{mix("#016bb4", 0.10 + 0.03 * (len(KS) - n))}" stroke="#7fb3dc" stroke-width="2"/>')
    ax, ay = x0 + gw, y0
    o = 12   # the axis runs just outside the corners of the layers, a tick at each layer
    nl = len(KS) - 1
    tx, ty = ax + nl * dx + o + 34, ay - nl * dy + o - 34   # arrow tip
    lay.append(f'<path d="M{ax + o},{ay + o} L{tx},{ty}" stroke="#000" stroke-width="2.5" fill="none" marker-end="url(#kax)"/>')
    lay.append('<defs><marker id="kax" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,0 L10,5 L0,10 z" fill="#000"/></marker></defs>')
    for n, K in enumerate(KS):
        cx, cy = ax + n * dx + o, ay - n * dy + o
        lay.append(f'<path d="M{cx - 5},{cy - 5} L{cx + 5},{cy + 5}" stroke="#000" stroke-width="2.5"/>')
        lay.append(f'<text x="{cx + 10}" y="{cy + 16}" font-size="20" font-weight="{700 if n in (0, nl) else 400}" fill="#000">{K}</text>')
    lay.append(f'<text x="{tx}" y="{ty - 16}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Files per diff, <tspan font-style="italic">K</tspan></text>')
    # the block
    blk = [f'<rect x="{x0}" y="{y0}" width="{gw}" height="{gh}" fill="#eaf4fe" stroke="#016bb4" stroke-width="2"/>']
    tot = [f'<text x="{x0 + gw / 2}" y="{y0 + gh / 2 - 6}" text-anchor="middle" font-size="30" font-weight="700" fill="#054b79">{len(LENS) * len(PCTS) * 200:,} file pairs</text>',
           f'<text x="{x0 + gw / 2}" y="{y0 + gh / 2 + 30}" text-anchor="middle" font-size="24" fill="#054b79">from git’s own history</text>']
    rows = [f'<line x1="{x0}" y1="{y0 + r * ch}" x2="{x0 + gw}" y2="{y0 + r * ch}" stroke="#ffffff" stroke-width="3"/>' for r in range(1, nr)]
    for r, L in enumerate(LENS):
        y = y0 + (nr - 1 - r) * ch
        rows.append(f'<text x="{x0 - 12}" y="{y + ch / 2 + 8}" text-anchor="end" font-size="22" fill="#5f6473">{lfmt(L)}</text>')
    rows.append(f'<text transform="translate({x0 - 100} {y0 + gh / 2}) rotate(-90)" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines per file</text>')
    cols = [f'<line x1="{x0 + c * cw}" y1="{y0}" x2="{x0 + c * cw}" y2="{y0 + gh}" stroke="#ffffff" stroke-width="3"/>' for c in range(1, nc)]
    for c, p in enumerate(PCTS):
        cols.append(f'<text x="{x0 + c * cw + cw / 2}" y="{y0 + gh + 30}" text-anchor="middle" font-size="22" fill="#5f6473">{p} %</text>')
    cols.append(f'<text x="{x0 + gw / 2}" y="{y0 + gh + 66}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines changed</text>')
    n200, nk = [], []
    for r in range(nr):
        for c in range(nc):
            cx, cy = x0 + c * cw + cw / 2 + 6, y0 + r * ch + ch / 2 + 7
            n200.append(f'<text x="{cx}" y="{cy}" text-anchor="end" font-size="20" font-weight="600" fill="#054b79">200</text>')
            nk.append(f'<text x="{cx}" y="{cy}" font-size="20" font-weight="600" fill="#054b79">/<tspan font-style="italic">K</tspan></text>')
    body = (svg(' fragment', 'Layers behind the grid, one per number of files per diff K, from 1 to 100.', lay, 5)
            + svg('', 'One block of file pairs.', blk)
            + svg(' fragment fout', 'The number of pairs in the block.', tot, 1)
            + svg(' fragment', 'The block cut into 9 file lengths, from 100 to 25,600 lines.', rows, 1)
            + svg(' fragment', 'Each length cut into 7 shares of changed lines, from 1 to 80 %.', cols, 2)
            + svg(' fragment', '200 pairs in every cell.', n200, 3)
            + svg(' fragment', 'Each cell: 200 / K diffs of K files.', nk, 4)
            + '<div class="gpanel" style="left:1100px; top:300px; width:692px;">\n<div class="card tight">\n'
            '<p class="sentence kw"><b>Real files</b>: git’s last 1,000 commits</p>\n'
            '<p class="sentence kw fragment" data-fragment-index="1"><b>Evened out</b>: 200 files cut by size</p>\n'
            '<p class="sentence kw fragment" data-fragment-index="2"><b>Rewritten</b>: 1&#160;…&#160;80&#160;% of lines changed</p>\n'
            '<p class="sentence kw fragment" data-fragment-index="3"><b>200 pairs</b> per cell</p>\n'
            '<p class="sentence kw fragment" data-fragment-index="4">Cut into <b>diffs of <i>K</i> files</b>, one after another</p>\n'
            '<p class="sentence kw fragment" data-fragment-index="5">For <b><i>K</i>&#160;=&#160;1&#160;…&#160;100</b></p>\n'
            '<p class="sentence fragment" data-fragment-index="5"><b>Measured:</b> the time of one diff, averaged over all the diffs of the cell.</p>\n'
            '</div>\n</div>\n')
    write('data', 'What is our test dataset?', '', body,
          f"Our test dataset. We start from real files: the old files of git's last 1,000 commits. "
          "We put them end to end and evened them out: for each length, 200 files cut to exactly 100 lines, 200, and so on up to 25,600 lines. "
          "Then we rewrite each file with git's own hunks until 1 to 80 percent of its lines change. That gives a grid, and each cell holds 200 pairs. "
          "These pairs are samples, not one big diff. So we cut the 200 pairs of a cell into diffs of K files, 200 over K diffs, run one after another, like successive commits; "
          "each version may only work in parallel inside one diff. And we do this for K equal 1, 2, 5, 10, 20, 50 and 100: one layer of the grid per K. "
          "We report the time of one diff, averaged over all the diffs of the cell; each measure is the median of 5 rounds, or 3 or 1 for runs over 15 or 60 seconds.", chap='3 – OUR TEST DATASET')


def wins(a, b, K):
    """cells where b is faster than a, and the largest gain either way"""
    r = r_(a, b, K)
    return sum(v > 1 for v in r), max(r), 1 / min(r)


def curve_slides():
    lo = {v: min(tm(100, p, v, 1) for p in PCTS) for v in VERS}
    g12 = (tm(12800, 1, 'git', 1), tm(12800, 80, 'git', 1))
    b12 = [tm(12800, p, 'bp-cpu', 1) for p in PCTS]
    write('changes', 'Why does Myers lose when many lines change?',
          'Zoom on the map at <b>one file</b> per diff (<i>K</i> = 1): the time against the changes; the files double in length at each step, from 100 to 25,600 lines.',
          gif_img('changes', 'Animated chart: time of one file for git, Myers GPU, bit-parallel CPU and bit-parallel GPU against the share of changed lines, one step per file length.'),
          f"Why does the map look like this? Here is a zoom at one file per diff: the time to diff one single file, against the share of changed lines; the animation doubles the length at each step. "
          f"On files of 100 lines, bit-parallel on the CPU needs {say_ms(lo['bp-cpu'])} at best and git {say_ms(lo['git'])}, "
          f"while both GPU versions need about {min(lo['bp-gpu'], lo['myers-gpu']):.2f} milliseconds at least: that is the fixed cost of the GPU, allocation, launch and copies. "
          f"As the files grow, git climbs with the changes: on 12,800 lines from {say_ms(g12[0])} at 1 percent to {say_ms(g12[1])} at 80 percent. "
          f"Bit-parallel on the CPU grows far less, {max(b12) / min(b12):.1f} times at most, because its work follows the lines, not the changes. "
          f"Bit-parallel on the GPU drops below it on long files once a few percent of the lines change.")
    write('sizes', 'Why does the GPU lose on small files?',
          'Zoom on the map at <b>one file</b> per diff (<i>K</i> = 1): the time against the file length; each step is a share of changed lines, from 1 to 80 %.',
          gif_img('sizes', 'Animated chart: time of one file for the four versions against the file length, one step per share of changed lines.'),
          f"Why? Again a zoom at one file per diff, now against the length of the file, one step per share of changed lines. "
          f"Both GPU curves start on a floor of about {min(lo['bp-gpu'], lo['myers-gpu']):.2f} milliseconds, the fixed cost of the GPU, far above the CPU on small files. "
          f"With 1 percent changed, git stays the fastest on long files: {say_ms(tm(25600, 1, 'git', 1))} for 25,600 lines, "
          f"against {say_ms(tm(25600, 1, 'bp-gpu', 1))} for bit-parallel on the GPU. "
          f"As the changes grow, git and Myers on the GPU rise steeply, and the two bit-parallel curves stay low: at 80 percent and 6,400 lines, "
          f"git takes {say_ms(tm(6400, 80, 'git', 1))}, bit-parallel on the CPU {say_ms(tm(6400, 80, 'bp-cpu', 1))}.")


def map_slides():
    n = len(LENS) * len(PCTS)
    mg1, bg1, mg20, bg20 = wins('myers-cpu', 'myers-gpu', 1), wins('bp-cpu', 'bp-gpu', 1), wins('myers-cpu', 'myers-gpu', 20), wins('bp-cpu', 'bp-gpu', 20)
    mgm, bgm = wins('myers-cpu', 'myers-gpu', KM), wins('bp-cpu', 'bp-gpu', KM)
    bg50 = wins('bp-cpu', 'bp-gpu', 50)
    write('gpuwin', 'When does the GPU pay off?',
          'Time on the CPU ÷ time on the GPU, same algorithm, for <b>one diff of <i>K</i> files</b>.',
          gif_img('gpuwin', 'Animated maps over K = 1 to 100: speed-up of the GPU over the CPU for Myers and for bit-parallel, per file length and share of changed lines.', MAPH, 250)
          + trends(128, 800, [
                ('Long files, few changes → CPU, even at <i>K</i> = 100.', [('HARDWARE', 'A GPU thread walks the equal lines about 10× slower.')]),
                ('Long files, many changes → GPU, a little.', [('HARDWARE', 'The warp shares the many diagonals of each round.')])])
          + trends(960, 832, [
                ('Long files, few changes → GPU, from <i>K</i> = 1.', [('HARDWARE', 'The 32 threads split the rows and all work at each step.')]),
                ('Longest files, many changes → CPU, even with a very large <i>K</i>.', [('HARDWARE', 'One warp per file, 32 slow threads for the whole table, the rest of the GPU waits. One CPU core alone is faster.')])])
          + trends(128, 1664, [
                ('Beyond <i>K</i> = 32 → the GPU, almost everywhere, for both algorithms.', [('HARDWARE', 'Parallelism between files. The CPU has 32 cores, the GPU runs all <i>K</i> files at once.')])], top=905, center=True),
          f"Does the GPU pay off? Each cell: the CPU time divided by the GPU time, same algorithm; green, the GPU wins; the animation goes from diffs of one file to diffs of 100 files. "
          f"With one file, the GPU gets a single warp: Myers on the GPU wins {mg1[0]} of the {n} cells, bit-parallel on the GPU {bg1[0]}, up to {bg1[1]:.1f} times, on long files with a few percent changed. "
          f"Small files are deep red: the fixed cost of the GPU, about 0.1 to 0.2 milliseconds per diff, is more than the whole diff on the CPU. "
          f"With 20 files per diff, the GPU has 20 warps and the CPU 20 threads: the GPU now wins {mg20[0]} cells for Myers and {bg20[0]} for bit-parallel. "
          f"Then it tips: with 50 files bit-parallel on the GPU wins {bg50[0]} cells, with 100 files {bgm[0]}, up to {bgm[1]:.0f} times, and Myers on the GPU {mgm[0]}. "
          f"The reason is our machine: its CPU has 32 cores, so beyond 32 files the CPU barely gains, while the GPU has 72 multiprocessors and keeps gaining. "
          f"A CPU with more cores would move this point. A trap on short files: at large K the GPU beats our CPU threads, which are slower than one thread there; "
          f"against one CPU thread the GPU wins only from about 400 lines.")
    c1, g1, c20 = wins('myers-cpu', 'bp-cpu', 1), wins('myers-gpu', 'bp-gpu', 1), wins('myers-cpu', 'bp-cpu', 20)
    write('algo', 'Which algorithm is faster?',
          'Time of Myers ÷ time of bit-parallel on the same device, for <b>one diff of <i>K</i> files</b>.',
          gif_img('algo', 'Animated maps over K = 1 to 100: speed-up of bit-parallel over Myers on the CPU and on the GPU.', MAPH, 250)
          + trends(128, 800, [
                ('Long files, few changes → Myers.', [('ALGORITHM', 'Its extra work grows as <i>D</i>², bit&#8209;parallel’s as <i>M</i>·<i>D</i>.')]),
                ('Many changes → bit&#8209;parallel, by far.', [('ALGORITHM', '<i>D</i>² explodes.')]),
                ('Short files, few changes → close, moves with <i>K</i>.', [('FIXED COST', 'A few µs of work, the threads cost more than that.')])])
          + trends(960, 832, [
                ('Short files → equal.', [('FIXED COST', 'The GPU’s 0.1 ms per diff outweighs both.')]),
                ('Long files, few changes → bit&#8209;parallel.', [('HARDWARE', 'Myers walks the equal lines on one slow GPU thread.')]),
                ('Many changes → bit&#8209;parallel, by far.', [('ALGORITHM', '<i>D</i>² explodes.')])]),
          f"Next, the algorithm, each on the same device; green, bit-parallel wins. On the CPU, with one file per diff, bit-parallel wins {c1[0]} of the {n} cells, "
          f"up to {c1[1]:.0f} times with many changes, because its work follows the lines and not the changes; Myers keeps long files with 1 or 2 percent changed, by up to {c1[2]:.1f} times. "
          f"On the GPU bit-parallel wins {g1[0]} cells. The map hardly moves with K: the algorithm matters inside each file, whatever the number of files. "
          f"The one corner that moves, short files with few changes, is not the algorithm: with a few microseconds of work per file, what we time there is the threads.")
    gmm = r_('git', 'myers-cpu', KM)
    bestm = cells_of(lambda L, p: tm(L, p, 'git', KM) / min(tm(L, p, v, KM) for v in VERS))
    gm1 = r_('git', 'myers-cpu', 20)
    best1 = cells_of(lambda L, p: tm(L, p, 'git', 1) / min(tm(L, p, v, 1) for v in VERS))
    best20 = cells_of(lambda L, p: tm(L, p, 'git', 20) / min(tm(L, p, v, 20) for v in VERS))
    write('gain', 'How much faster than git?',
          'One diff of <i>K</i> files, git on one thread, one file after another. × shows how many times faster than git the version is.',
          gif_img('gain', 'Animated maps over K = 1 to 100: speed-up over git of Myers CPU with files in parallel, and of the fastest version.', MAPH, 250)
          + trends(128, 800, [
                ('Small files, few changes → git.', [('FIXED COST', 'A few µs per file, the threads cost more than that.')]),
                ('Elsewhere → Myers CPU, more and more as <i>K</i> grows.', [('HARDWARE', 'The <i>K</i> files run on up to 32 cores at once.')])])
          + trends(960, 832, [
                ('Long files, many changes → much faster, more as <i>K</i> grows.', [('ALGORITHM', 'bit&#8209;parallel’s work grows as <i>M</i>·<i>D</i>, git’s as <i>D</i>².'),
                                                                               ('HARDWARE', 'Threads or the GPU run the <i>K</i> files at once.')]),
                ('Small files, few changes → close to git.', [('FIXED COST', 'Little work to save, the threads or the GPU cost more.')])]),
          f"How much faster than git as it is? Left, our first step only: git's own code with one thread per file. With one file it is git itself; with 20 files it gains up to {max(gm1):.1f} times, "
          f"but on small diffs it loses, by up to {1 / min(gm1):.1f} times: spreading such small diffs over threads costs more than it saves. "
          f"Right, the fastest of the versions: with one file it beats git by up to {max(best1):.0f} times, median {sorted(best1)[len(best1) // 2]:.1f}; "
          f"with 20 files by up to {max(best20):.0f} times, median {sorted(best20)[len(best20) // 2]:.1f}; with 100 files by up to {max(bestm):.0f} times, median {sorted(bestm)[len(bestm) // 2]:.1f}. "
          f"The large gains are where many lines change.")
    share = {K: {} for K in KS}
    for K in KS:
        for row in best_cells(VERS, K)[1]:
            for w, _ in row:
                share[K][w] = share[K].get(w, 0) + 1
    def say(K):
        return ', '.join(f"{NAME[v]} {c}" for v, c in sorted(share[K].items(), key=lambda kv: -kv[1]))
    write('choose', 'Which version should we use?',
          'The fastest of the five versions for one diff of <i>K</i> files. × shows how many times faster it is than the second.',
          gif_img('choose', 'Animated map over K = 1 to 100: the fastest of the five versions in each cell, shaded by its lead over the second.', 480, 250)
          + trends(400, 1320, [
                ('git → few changes, on long files at <i>K</i> = 1, then on small files.', [('ALGORITHM', 'With <i>D</i> small, git has little work.'),
                                                                                        ('FIXED COST', 'Threads and the GPU cost more than they bring.')]),
                ('Bit&#8209;parallel CPU → short files at <i>K</i> = 1, the longest files with many changes at any <i>K</i>.', [('ALGORITHM', 'On short files, one thread of it beats git.'),
                                                                                        ('HARDWARE', 'One warp per file, 32 slow threads for the whole table, the rest of the GPU waits. One CPU core alone is faster.')]),
                ('Bit&#8209;parallel GPU → long files from <i>K</i> = 1, almost everything once <i>K</i> passes 32.', [('HARDWARE', 'The CPU has 32 cores, the GPU still runs all <i>K</i> files at once.')])], top=715),
          f"So which one? Each cell shows the fastest version; the deeper the colour, the larger its lead. With one file per diff, cells won: {say(1)}. "
          f"With 2 files: {say(2)}. With 20 files: {say(20)}. With 50 files: {say(50)}. With 100 files: {say(KM)}. "
          f"Up to 20 files, bit-parallel on the GPU spreads down to smaller files, git keeps small files with few changes, where threads cost more than they bring, "
          f"and bit-parallel on the CPU keeps the cells where most lines change. From 50 files, more than the 32 cores of our CPU, bit-parallel on the GPU takes almost the whole map. "
          + (f"Myers on the GPU wins only {share[KM]['myers-gpu']} cells, at 100 files." if share[KM].get('myers-gpu') else "Myers on the GPU never wins."))


REAL_CELLS_K = 'results/real_cells_k.tsv'   # scripts/real_cells_k.py: the real files of git-log on the grid, median K


def kgrid_real_pcts():
    return [1.0, 2.0, 4.9, 9.8, 19.6, 39.5, 77.4]   # as scripts/real_cells.py
REAL_SIZES = 'data/commits.sizes'   # group sizes of git's last 1,000 commits (994 with files), as on the server
BARS = [('git', 'git (1 thread)'), ('bp-cpu-1', 'Bit-parallel CPU, 1 thread'), ('bp-cpu', 'Bit-parallel CPU, thread per file'),
        ('myers-cpu', 'Myers CPU, thread per file'), ('bp-gpu', 'Bit-parallel GPU'), ('myers-gpu', 'Myers GPU')]
BARHUE = dict(HUE, **{'bp-cpu-1': '#0f766e'})


def real_runs():
    """version -> list of (ms per commit) over the real-commit jobs (several jobs: all their rounds)."""
    runs, stats = {}, None
    for d in dirs:
        with open(f'{d}/times.tsv') as f:
            for r in f.read().split('\n')[1:]:
                x = r.split('\t')
                if len(x) > 5 and x[0] == 'real/git-log/min':
                    runs.setdefault(x[1], []).extend(float(v) / int(x[3]) for v in x[5].split())
        with open(f'{d}/stats.tsv') as f:
            for r in f.read().split('\n'):
                if r.startswith('real/git-log/min'):
                    stats = r.split('\t')
    import statistics
    return {v: statistics.median(x) for v, x in runs.items()}, stats


def real_slide():
    t, st = real_runs()
    sizes = sorted(int(x) for x in open(REAL_SIZES).read().split())
    # scripts/real_cells_k.py: per cell, the real files that fall in it and the median K of their commits
    rk = [ln.split('\t') for ln in open(REAL_CELLS_K).read().split('\n')[1:] if ln.strip()]
    cnt = {L: [0] * len(PCTS) for L in LENS}
    medk = {L: [None] * len(PCTS) for L in LENS}
    for r in rk:
        L, c = int(r[0]), [f'{p:g}' for p in kgrid_real_pcts()].index(r[1])
        cnt[L][c] = int(r[2])
        medk[L][c] = float(r[3]) if r[3] else None
    tot = sum(sum(v) for v in cnt.values())
    KMAXR = 8
    def kfill(k):
        return mix('#016bb4', 0.12 + 0.88 * min(1, math.log2(k) / math.log2(KMAXR)))
    rows = []
    for i, L in enumerate(LENS):
        row = []
        for j, p in enumerate(PCTS):
            c = cnt[L][j]
            if not c:
                row.append(('#f4f5f8', '#5f6473', '0 %'))
                continue
            sh = 100 * c / tot
            a = 0.12 + 0.88 * min(1, math.log2(medk[L][j]) / math.log2(KMAXR))
            row.append((kfill(medk[L][j]), '#ffffff' if a > 0.5 else '#000000', f'{sh:.0f} %' if sh >= 0.5 else '&lt;1 %'))
        rows.append(row)
    DY = 0
    o = [grid_svg(330, 400 + DY, '', rows, 66, 40, 18),
         f'<text x="{330 + 7 * 33}" y="{370 + DY}" text-anchor="middle" font-size="26" font-weight="700" fill="#000">Where their {tot:,} files fall (% of the files)</text>']
    lx = 250
    o.append(f'<text x="{lx}" y="{309 + DY}" font-size="24" font-weight="600" fill="#000">Colour: median <tspan font-style="italic">K</tspan> of their commits</text>')
    for n, k in enumerate((1, 2, 4, 8)):
        x = lx + 420 + n * 70
        o.append(f'<rect x="{x}" y="{286 + DY}" width="34" height="30" fill="{kfill(k)}"/>')
        o.append(f'<text x="{x + 40}" y="{309 + DY}" font-size="24" fill="#000">{k}</text>')
    ob = []
    bars = [(v, lab, t[v]) for v, lab in BARS if v in t]
    bx, by, bw, bh, gap = 1300, 400 + DY, 330, 44, 22
    ncom = len(sizes)
    top = max(x[2] for x in bars) * ncom
    best = min(bars, key=lambda x: x[2])[0]
    ob.append(f'<text x="{bx - 260 + (bw + 260) / 2}" y="{370 + DY}" text-anchor="middle" font-size="26" font-weight="700" fill="#000">On this sample: all {ncom} commits, one after another</text>')
    for i, (v, lab, ms) in enumerate(bars):
        y = by + i * (bh + gap)
        tot_ms = ms * ncom
        w = bw * tot_ms / top
        cpu1 = v == 'bp-cpu-1'
        bold = 700 if v in ('git', best) else 400
        ob.append(f'<text x="{bx - 16}" y="{y + bh / 2 + 9}" text-anchor="end" font-size="24" font-weight="{bold}" fill="#000">{lab}</text>')
        ob.append(f'<rect x="{bx}" y="{y}" width="{w:.1f}" height="{bh}" fill="{BARHUE[v] if not cpu1 else "#ffffff"}" stroke="{BARHUE[v]}" stroke-width="3"/>')
        ob.append(f'<text x="{bx + w + 12:.1f}" y="{y + bh / 2 + 9}" font-size="24" font-weight="700" fill="#000">{tot_ms:.0f} ms'
                  + (f'<tspan fill="#15803d">  fastest</tspan>' if v == best else '') + '</text>')
    body = ('<svg class="garrows" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="Real commits: where their files fall on the grid, as a share of the files, coloured by the median number of files of their commits.">\n'
            + '\n'.join(o) + '\n</svg>\n'
            '<svg class="garrows fragment" data-fragment-index="1" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="The time of each version to diff all the commits of the sample, one after another.">\n'
            + '\n'.join(ob) + '\n</svg>\n'
            + trends(160, 760, [(f'Almost every file is short with few changes, in commits of a few files.', [('', '→ Where git does well on the maps.')])], top=850)
            + trends(1000, 780, [('Only bit&#8209;parallel on one thread beats git.', [('FIXED COST', 'Such small diffs are little work, threads or the GPU cost more.'),
                                                                     ('ALGORITHM', 'On one thread, bit&#8209;parallel beats Myers on short files.')])], top=850, idx=1))
    med = sizes[len(sizes) // 2]
    p90 = sizes[int(0.9 * len(sizes))]
    few = sum(cnt[L][j] for L in LENS for j in range(2)) / tot
    order = sorted(bars, key=lambda x: x[2])
    write('real', 'And in real life, on everyday commits?',
          '<span style="font-size:32px; font-weight:600;">For example, git’s last 1,000 commits.</span>',
          body,
          f"Finally, real commits. We diffed git's last 1,000 commits one after another, each commit one diff: {len(sizes)} diffs with {sum(sizes):,} files. "
          f"Half of the commits change a single file, 90 percent at most {p90}, the largest {sizes[-1]}. First, where their files fall on our grid, in percent of the files; the colour is the median number of files K of their commits, from 1 to 8: "
          f"{100 * few:.0f} percent have 2 percent of their lines changed or less, and K stays small. Then, on the click, what each of our versions would take for the whole sample, the {len(sizes)} commits one after another: "
          + ', '.join(f"{SPOKEN[v]} {ms * len(sizes):.0f} milliseconds" for v, lab, ms in order) + ". "
          f"A commit is a fraction of a millisecond of work. One thread per file costs more than it saves, and it is not the start of the threads: kept spinning, they give "
          f"{say_ms(t['myers-cpu-spin'])} and {say_ms(t['bp-cpu-spin'])}. The GPU's fixed cost alone is larger than git's whole diff. "
          f"The winner is the better algorithm on one thread: bit-parallel on the CPU, {t['git'] / t['bp-cpu-1']:.1f} times faster than git. "
          "So for everyday commits the CPU is the right place; the GPU pays off for long files with many changes, and for large batches of files, like a diff between two releases.",
          chap='5 – IN REAL LIFE')


def release_slide():
    """git's release diffs, each one diff operation of all its files."""
    rel, st = {}, {}
    for d in dirs:
        with open(f'{d}/times.tsv') as f:
            for r in f.read().split('\n')[1:]:
                x = r.split('\t')
                if len(x) > 5 and x[0].startswith('release/'):
                    rel.setdefault(x[0], {})[x[1]] = float(x[4])   # total of the input
        with open(f'{d}/stats.tsv') as f:
            for r in f.read().split('\n'):
                x = r.split('\t')
                if len(x) > 5 and x[0].startswith('release/'):
                    st[x[0]] = x
    names = sorted(rel)
    lab = {n: n.split('rel-')[1].replace('.0-', ' → ').replace('.0', '') for n in names}
    vers = [('git', 'git (1 thread)'), ('myers-cpu', 'Myers CPU'), ('bp-cpu-1', 'Bit-parallel CPU, 1 thread'),
            ('bp-cpu', 'Bit-parallel CPU'), ('myers-gpu', 'Myers GPU'), ('bp-gpu', 'Bit-parallel GPU')]
    top = max(v for n in names for v in rel[n].values())
    # one panel per release, the same scale for all; version names once, on the left
    o, lx, px, pw, bw, bh, gap = [], 530, 550, 424, 300, 42, 16
    y0 = 480
    for i, (v, lb) in enumerate(vers):
        y = y0 + i * (bh + gap)
        o.append(f'<text x="{lx - 4}" y="{y + bh / 2 + 9}" text-anchor="end" font-size="24" font-weight="{700 if v in ("git", "bp-gpu") else 400}" fill="#000">{lb}</text>')
    for j, n in enumerate(names):
        x = px + j * pw
        o.append(f'<text x="{x}" y="{y0 - 62}" font-size="30" font-weight="800" fill="#054b79">git {lab[n]}</text>')
        o.append(f'<text x="{x}" y="{y0 - 26}" font-size="24" fill="#5f6473">{int(st[n][1]):,} changed files</text>')
        for i, (v, lb) in enumerate(vers):
            y = y0 + i * (bh + gap)
            ms = rel[n][v]
            w = max(2.0, bw * ms / top)
            hollow = v == 'bp-cpu-1'
            o.append(f'<rect x="{x}" y="{y}" width="{w:.1f}" height="{bh}" fill="{"#ffffff" if hollow else BARHUE[v]}" stroke="{BARHUE[v]}" stroke-width="{3 if hollow else 0}"/>')
            o.append(f'<text x="{x + w + 10:.1f}" y="{y + bh / 2 + 9}" font-size="24" font-weight="{700 if v == "bp-gpu" else 400}" fill="#000">{ms:.0f} ms</text>' if ms >= 9.5 else
                     f'<text x="{x + w + 10:.1f}" y="{y + bh / 2 + 9}" font-size="24" font-weight="{700 if v == "bp-gpu" else 400}" fill="#000">{ms:.1f} ms</text>')
    body = ('<svg class="garrows arrive" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="Release diffs of git: total time of each version, one diff of all the files, one panel per release.">\n'
            + '\n'.join(o) + '\n</svg>\n')
    g = [rel[n]['git'] / rel[n]['bp-gpu'] for n in names]
    bg_list = ', '.join(f"{rel[n]['bp-gpu']:.1f}" for n in names)
    c = [min(rel[n][v] for v in ('bp-cpu', 'bp-cpu-1', 'myers-cpu', 'git')) / rel[n]['bp-gpu'] for n in names]
    write('release', 'When would ours pay off?',
          '<span style="font-size:32px; font-weight:600;">A large diff, for example between two versions of git.</span>',
          body,
          f"The other end: a large diff, between two releases of git, {', '.join(f'{int(st[n][1]):,}' for n in names)} changed files, each done as one diff. "
          f"Here the GPU has hundreds of warps, and bit-parallel on the GPU takes {bg_list} milliseconds: "
          f"{min(g):.0f} to {max(g):.0f} times faster than git, and {min(c):.1f} to {max(c):.1f} times faster than the best CPU version. "
          "On the CPU, more threads barely help: bit-parallel on 64 threads is hardly faster than on one, because the largest files, near 30,000 lines, take most of the time; "
          "and Myers with a thread per file is even slower than git. So the GPU pays off when one diff is large.", chap='5 – IN REAL LIFE')


def trust_slide():
    body = '''<div class="body">
<div class="pcblock pc-good">
<p class="pc-t">Strengths</p>
<p class="pc-l"><b>Exact</b> – all our versions are correct: they give the minimal diff, as git does.</p>
<p class="pc-l"><b>Fair to git</b> – git’s own code, as git runs it: one thread, one file after another (whatever <i>K</i>).</p>
<p class="pc-l"><b>Controlled and real</b> – an exhaustive grid, to see the weight of each variable: file length, share of changes and <i>K</i>; checked on 1,000 real commits and 3 release diffs.</p>
</div>
<div class="pcblock pc-bad">
<p class="pc-t">Limits</p>
<p class="pc-l"><b>One machine</b> – a 2018 GPU against a CPU of 32 cores.</p>
<p class="pc-l"><b>GPU time</b> – starting the GPU, about 0.3 s per process, is not counted (could be added).</p>
<p class="pc-l"><b>Small samples at large <i>K</i></b> – 200 pairs ÷ a large <i>K</i> leave few diffs per cell.</p>
<p class="pc-l"><b>Bit-parallel on one thread</b> – only run on real commits and releases, not on the grid.</p>
</div>
<p class="pc-next"><b>Next steps</b> – more pairs per cell, the time of every diff to measure the noise, more repositories.</p>
</div>
'''
    open(f'{proj}/slides/trust.html', 'w').write(f"""<section id="trust" class="content">
<p class="chapter">6 – WHAT WE LEARNED</p>
<p class="title">Can we trust these results?</p>
{body}<div class="pageno"></div>
<aside>Can we trust these numbers? Strengths: every diff of our versions has git's minimal number of changes and is a valid diff, measured with and without groups, and with no memory error. The comparison is fair to git: we use git's own code, the way git runs it, on one thread, one file after another, and every version diffs exactly the same groups of files. The grid is controlled, one exact length and share of changes per cell, and we checked the conclusions on 1,000 real commits and on three release diffs. Limits: one machine, a 2018 GPU against a CPU of 32 cores, so other chips would move the borders: beyond 32 files per diff our CPU barely gains, while the GPU keeps gaining. The timer starts with the lines in memory: reading the files, the same for every version, and starting the GPU are not counted; we measured the start of the GPU at about 0.3 seconds per process, nothing for a diff server that stays up, but far more than one commit's diff for a single git diff command. With 200 pairs per cell, K equal 100 leaves only 2 diffs per cell, and the one-thread version of bit-parallel on the CPU was only run on the real commits and releases, not on the grid. So the next step is more measurement rather than more code: more pairs per cell, the time of every single diff to see the noise, and other repositories than git.</aside>
</section>
""")


if __name__ == '__main__':
    if mode == 'frames':
        frames()
        short = {'git': 'git', 'myers-cpu': 'MC', 'myers-gpu': 'MG', 'bp-cpu': 'BC', 'bp-gpu': 'BG'}
        for K in KS:
            table(f'K={K}: best of five (lead)', lambda L, p: best_cells(VERS, K)[1][LENS.index(L)][PCTS.index(p)], lambda v: f'{short[v[0]]} {v[1]:.2f}')
    else:
        import json
        BLOBS = json.load(open(blobs_file))
        data_slide()
        map_slides()
        real_slide()
        release_slide()
        trust_slide()
