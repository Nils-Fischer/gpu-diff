"""Evaluation slides from the controlled grid (scripts/make_ladder.sh).
Usage: python3 build_ladder.py PROJECT_DIR RESULT_DIR...

Inputs ladder/L<LLLLL>-t<PP>: 200 pairs whose old files have exactly L lines,
rewritten so that about PP % of the lines change (the same old files for
every PP of one L). Times: median of the rounds of every job that measured
the input.
  changes: time against the share of changed lines, two lengths;
  sizes:   time against the file length, few and many changes;
  gpuwin:  speed-up of the GPU for each algorithm (two maps);
  choose:  the fastest version in each cell, with and without a GPU.
Prints the tables it draws."""
import math
import statistics
import sys

proj, dirs = sys.argv[1], sys.argv[2:]
T, S, RUNS = {}, {}, {}
for d in dirs:
    for line in open(f'{d}/times.tsv').read().split('\n')[1:]:
        if line:
            f = line.split('\t')
            RUNS.setdefault(f[0], {}).setdefault(f[1], []).extend(float(x) for x in f[4].split())
    for line in open(f'{d}/stats.tsv').read().split('\n')[1:]:
        if line and not line.startswith('input'):
            f = line.split('\t')
            S[f[0]] = {'pairs': int(f[1]), 'median': float(f[2]), 'max': int(f[3]), 'total': int(f[4]), 'pct': float(f[5])}

# median of all the rounds of every job that measured the input: robust to one stray round either way
T = {n: {k: statistics.median(v) for k, v in tools.items()} for n, tools in RUNS.items()}

LENS = [100, 200, 400, 800, 1600, 3200, 6400, 12800, 25600]
PCTS = [1, 2, 5, 10, 20, 40, 80]
NAME = {'xdiff': 'Myers CPU (git)', 'gpudiff-myers': 'Myers GPU', 'bpcpu': 'Bit-parallel CPU', 'gpudiff': 'Bit-parallel GPU'}
TOOLS = [('xdiff', '#5f6473', True), ('gpudiff-myers', '#5f6473', False), ('bpcpu', '#6d28d9', True), ('gpudiff', '#6d28d9', False)]
CLOSE = 1.2   # a gap of 1.2x or less, as printed, gets an orange frame
GREEN, RED, WARN = '#15803d', '#b91c1c', '#b45309'
STYLE = {'gpudiff': ('#6d28d9', '#ffffff'), 'bpcpu': ('#ddd0fb', '#000000'),
         'gpudiff-myers': ('#5f6473', '#ffffff'), 'xdiff': ('#c3c7d0', '#000000')}
CHAP = '3 – EVALUATION'


def nm(length, pct):
    return f'ladder/L{length:05d}-t{pct:02d}'


def t(length, pct):
    return T[nm(length, pct)]


def colpct(pct):  # measured share of changed lines of a column, mean over its lengths
    return sum(S[nm(L, pct)]['pct'] for L in LENS) / len(LENS)


def lfmt(v):
    return f'{v:,}'


def mix(hexcol, a):
    c = [int(hexcol[i:i + 2], 16) for i in (1, 3, 5)]
    return '#' + ''.join(f'{round(255 + (x - 255) * a):02x}' for x in c)


def fx(r):
    return f'{r:.1f}×' if r < 9.95 else f'{r:.0f}×'


# ---------- maps: columns = share of changed lines, rows = file length (bottom: 100 lines) ----------
CW, CH, Y0, XL, XR = 88, 46, 352, 300, 1140


def grid_svg(x0, title, cells):
    """cells[r][c] = (fill, text colour, text, close); r = length index, c = share index."""
    nr, nc = len(LENS), len(PCTS)
    o = [f'<text x="{x0 + nc * CW / 2}" y="{Y0 - 20}" text-anchor="middle" font-size="28" font-weight="700" fill="#000">{title}</text>']
    for r in range(nr):
        y = Y0 + (nr - 1 - r) * CH
        for c in range(nc):
            fill, tc, txt, close = cells[r][c]
            x = x0 + c * CW
            o.append(f'<rect x="{x}" y="{y}" width="{CW}" height="{CH}" fill="{fill}" stroke="#ffffff" stroke-width="3"/>')
            if close:
                o.append(f'<rect x="{x + 4}" y="{y + 4}" width="{CW - 8}" height="{CH - 8}" fill="none" stroke="{WARN}" stroke-width="4"/>')
            o.append(f'<text x="{x + CW / 2}" y="{y + CH / 2 + 8}" text-anchor="middle" font-size="22" font-weight="700" fill="{tc}">{txt}</text>')
        o.append(f'<text x="{x0 - 12}" y="{y + CH / 2 + 8}" text-anchor="end" font-size="22" fill="#5f6473">{lfmt(LENS[r])}</text>')
    for c, p in enumerate(PCTS):
        o.append(f'<text x="{x0 + c * CW + CW / 2}" y="{Y0 + nr * CH + 32}" text-anchor="middle" font-size="22" fill="#5f6473">{p} %</text>')
    o.append(f'<text x="{x0 + nc * CW / 2}" y="{Y0 + nr * CH + 70}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines changed</text>')
    o.append(f'<text transform="translate({x0 - 100} {Y0 + nr * CH / 2}) rotate(-90)" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines per file</text>')
    return '\n'.join(o)


def ratio_cells(cpu, gpu):
    rows = []
    for L in LENS:
        row = []
        for p in PCTS:
            r = t(L, p)[cpu] / t(L, p)[gpu]
            if round(r, 1) > CLOSE:
                a = 0.18 + 0.82 * min(1, math.log10(r))
                row.append((mix(GREEN, a), '#ffffff' if a > 0.55 else '#000000', fx(r), False))
            elif round(1 / r, 1) > CLOSE:
                a = 0.18 + 0.82 * min(1, -math.log10(r))
                row.append((mix(RED, a), '#ffffff' if a > 0.55 else '#000000', fx(r), False))
            else:
                row.append(('#ffffff', '#000000', fx(r), True))
        rows.append(row)
    return rows


def best_cells(tools):
    rows, win = [], []
    for L in LENS:
        row, wr = [], []
        for p in PCTS:
            v = t(L, p)
            o = sorted(tools, key=lambda k: v[k])
            r = v[o[1]] / v[o[0]]
            fill, tc = STYLE[o[0]]
            row.append((fill, tc, fx(r), round(r, 1) <= CLOSE))
            wr.append((o[0], r))
        rows.append(row)
        win.append(wr)
    return rows, win


def ring(side, r0, r1, c0, c1, num, idx, pos='right'):
    """An orange frame around length rows r0..r1 and share columns c0..c1 of a map, with its number."""
    x0 = (XL if side == 'L' else XR) + c0 * CW - 6
    y0 = Y0 + (len(LENS) - 1 - r1) * CH - 6
    w, h = (c1 - c0 + 1) * CW + 12, (r1 - r0 + 1) * CH + 12
    base = XL if side == 'L' else XR
    nx, ny = {'right': (x0 + w + 10, y0 - 2), 'top': (x0, y0 - 42), 'left': (x0 - 40, y0 - 2), 'axis': (base - 140, y0 - 2)}[pos]
    return (f'<div class="gring fragment" data-fragment-index="{idx}" style="left:{x0}px; top:{y0}px; width:{w}px; height:{h}px; border-color:{WARN};"></div>\n'
            f'<p class="gnote fragment" data-fragment-index="{idx}" style="left:{nx}px; top:{ny}px; width:36px; font-size:30px; font-weight:800; color:{WARN};">{num}</p>\n')


def notes3(items, top=872):
    o = []
    for i, (num, bold, text) in enumerate(items):
        o.append(f'<p class="gnote fragment" data-fragment-index="{i + 1}" style="left:{128 + i * 568}px; top:{top}px; width:530px;">'
                 f'<b style="color:{WARN};">{num}</b>&nbsp; <b>{bold}</b> {text}</p>\n'.replace(' %', '&nbsp;%'))
    return ''.join(o)


def legend_best(y):
    o, x = [], 300
    for k in ('gpudiff', 'bpcpu', 'gpudiff-myers', 'xdiff'):
        fill, _ = STYLE[k]
        o.append(f'<rect x="{x}" y="{y - 14}" width="28" height="28" fill="{fill}" stroke="#5f6473" stroke-width="1"/>')
        o.append(f'<text x="{x + 40}" y="{y + 9}" font-size="24" font-weight="600" fill="#000">{NAME[k]}</text>')
        x += 300
    o.append(f'<rect x="{x}" y="{y - 14}" width="28" height="28" fill="#ffffff" stroke="{WARN}" stroke-width="4"/>')
    o.append(f'<text x="{x + 40}" y="{y + 9}" font-size="24" font-weight="600" fill="#000">1.2× ahead or less</text>')
    return '\n'.join(o)


def write(sid, title, lead, svg, notes, extra='', label=''):
    open(f'{proj}/slides/{sid}.html', 'w').write(f'''<section id="{sid}" class="content">
<p class="chapter">{CHAP}</p>
<p class="title">{title}</p>
<p class="ginfo" style="left:128px; top:214px; width:1664px;">{lead}</p>
<svg class="garrows arrive" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="{label or title}">
{svg}
</svg>
{extra}<div class="pageno"></div>
<aside>{notes}</aside>
</section>
''')


# ---------- curves ----------
def lg(v):
    return math.log10(v)


def ytick(v):
    return f"{v:g} ms" if v < 1000 else f"{v / 1000:g} s"


def panel(x0, y0, w, h, title, series, xdom, xticks, xfmt, ylo, yhi, xlabel):
    o = [f'<text x="{x0 + w / 2}" y="{y0 - 22}" text-anchor="middle" font-size="28" font-weight="700" fill="#000">{title}</text>']

    def X(v):
        return x0 + (lg(v) - lg(xdom[0])) / (lg(xdom[1]) - lg(xdom[0])) * w

    def Y(v):
        return y0 + h - (lg(v) - lg(ylo)) / (lg(yhi) - lg(ylo)) * h
    d = ylo
    while d <= yhi * 1.001:
        o.append(f'<line x1="{x0}" y1="{Y(d):.1f}" x2="{x0 + w}" y2="{Y(d):.1f}" stroke="{"#5f6473" if d == ylo else "#e3e6f0"}" stroke-width="2"/>')
        o.append(f'<text x="{x0 - 12}" y="{Y(d) + 8:.1f}" text-anchor="end" font-size="24" fill="#5f6473">{ytick(d)}</text>')
        d *= 10
    for tk in xticks:
        o.append(f'<line x1="{X(tk):.1f}" y1="{y0 + h}" x2="{X(tk):.1f}" y2="{y0 + h + 10}" stroke="#5f6473" stroke-width="2"/>')
        o.append(f'<text x="{X(tk):.1f}" y="{y0 + h + 40}" text-anchor="middle" font-size="24" fill="#5f6473">{xfmt(tk)}</text>')
    o.append(f'<text x="{x0 + w / 2}" y="{y0 + h + 80}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">{xlabel}</text>')
    for key, col, cpu in TOOLS:
        pts = series[key]
        path = ' '.join(f'{X(x):.1f},{Y(y):.1f}' for x, y in pts)
        dash = ' stroke-dasharray="12 8"' if cpu else ''
        o.append(f'<polyline points="{path}" fill="none" stroke="{col}" stroke-width="4"{dash}/>')
        for x, y in pts:
            o.append(f'<circle cx="{X(x):.1f}" cy="{Y(y):.1f}" r="8" fill="{"#ffffff" if cpu else col}" stroke="{col}" stroke-width="4"/>')
    return '\n'.join(o)


def legend_svg(x, y):
    o = []
    for i, (key, col, cpu) in enumerate(TOOLS):
        xx = x + i * 380
        dash = ' stroke-dasharray="12 8"' if cpu else ''
        o.append(f'<line x1="{xx}" y1="{y}" x2="{xx + 60}" y2="{y}" stroke="{col}" stroke-width="4"{dash}/>')
        o.append(f'<circle cx="{xx + 30}" cy="{y}" r="8" fill="{"#ffffff" if cpu else col}" stroke="{col}" stroke-width="4"/>')
        o.append(f'<text x="{xx + 76}" y="{y + 9}" font-size="26" font-weight="600" fill="#000">{NAME[key]}</text>')
    return '\n'.join(o)


def curves(sid, title, lead, left, right, xdom, xticks, xfmt, xlabel, notes):
    vals = [y for g in (left[1], right[1]) for s in g.values() for _, y in s]
    ylo, yhi = 10 ** math.floor(lg(min(vals))), 10 ** math.ceil(lg(max(vals)))
    W, H, YP = 640, 400, 400
    svg = '\n'.join([legend_svg(250, 300),
                     panel(250, YP, W, H, left[0], left[1], xdom, xticks, xfmt, ylo, yhi, xlabel),
                     panel(1080, YP, W, H, right[0], right[1], xdom, xticks, xfmt, ylo, yhi, xlabel)])
    write(sid, title, lead, svg, notes, label=f'{title} Time of the four versions, two panels, log scales.')


def by_pct(L):
    return {k: [(S[nm(L, p)]['pct'], t(L, p)[k]) for p in PCTS] for k, _, _ in TOOLS}


def by_len(p):
    return {k: [(L, t(L, p)[k]) for L in LENS] for k, _, _ in TOOLS}


def table(label, f, fmt):
    print(label)
    print('L\\pct\t' + '\t'.join(f'{colpct(p):.1f}' for p in PCTS))
    for L in LENS:
        print(f'{L}\t' + '\t'.join(fmt(f(L, p)) for p in PCTS))


def changed_per_pair(L, p):
    """Mean changed lines per pair (removed + added) of a cell."""
    st = S[nm(L, p)]
    return st['pct'] / 100 * st['total'] / st['pairs']


def zoom_slide():
    """Bit-parallel: GPU speed-up of every cell against the changed lines per pair."""
    x0, y0, w, h = 250, 360, 860, 440
    xd, yd = (1, 100000), (0.3, 10)
    def X(v): return x0 + (lg(v) - lg(xd[0])) / (lg(xd[1]) - lg(xd[0])) * w
    def Y(v): return y0 + h - (lg(v) - lg(yd[0])) / (lg(yd[1]) - lg(yd[0])) * h
    o = []
    for v in (0.3, 0.5, 1, 2, 5, 10):
        style = 'stroke="#000000" stroke-width="3" stroke-dasharray="10 6"' if v == 1 else 'stroke="#e3e6f0" stroke-width="2"'
        o.append(f'<line x1="{x0}" y1="{Y(v):.1f}" x2="{x0 + w}" y2="{Y(v):.1f}" {style}/>')
        o.append(f'<text x="{x0 - 12}" y="{Y(v) + 8:.1f}" text-anchor="end" font-size="24" fill="#5f6473">{v:g}×</text>')
    o.append(f'<line x1="{x0}" y1="{y0 + h}" x2="{x0 + w}" y2="{y0 + h}" stroke="#5f6473" stroke-width="2"/>')
    for v in (1, 10, 100, 1000, 10000, 100000):
        o.append(f'<line x1="{X(v):.1f}" y1="{y0 + h}" x2="{X(v):.1f}" y2="{y0 + h + 10}" stroke="#5f6473" stroke-width="2"/>')
        o.append(f'<text x="{X(v):.1f}" y="{y0 + h + 40}" text-anchor="middle" font-size="24" fill="#5f6473">{v:,}</text>')
    o.append(f'<text x="{x0 + w / 2}" y="{y0 + h + 80}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Changed lines per pair (log scale)</text>')
    o.append(f'<text transform="translate({x0 - 90} {y0 + h / 2}) rotate(-90)" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Bit-parallel: CPU time ÷ GPU time</text>')
    o.append(f'<text x="{x0 + w - 8}" y="{Y(1) - 12:.1f}" text-anchor="end" font-size="22" fill="#000">GPU faster above, slower below</text>')
    lo, hi = (0x9e, 0xc5, 0xf0), (0x0b, 0x3f, 0x86)
    cols = ['#' + ''.join(f'{round(a + (b - a) * i / (len(LENS) - 1)):02x}' for a, b in zip(lo, hi)) for i in range(len(LENS))]
    o.append(f'<text x="{x0}" y="{y0 - 50}" font-size="24" font-weight="600" fill="#000">Lines per file</text>')
    for i, L in enumerate(LENS):
        lx = x0 + 180 + i * 76
        o.append(f'<circle cx="{lx}" cy="{y0 - 58}" r="10" fill="{cols[i]}"/>')
        o.append(f'<text x="{lx}" y="{y0 - 22}" text-anchor="middle" font-size="18" fill="#5f6473">{L:,}</text>')
    for i, L in enumerate(LENS):
        for p in PCTS:
            r = t(L, p)['bpcpu'] / t(L, p)['gpudiff']
            o.append(f'<circle cx="{X(changed_per_pair(L, p)):.1f}" cy="{Y(r):.1f}" r="11" fill="{cols[i]}" stroke="#ffffff" stroke-width="2"/>')
    def g(L, p): return t(L, p)['bpcpu'] / t(L, p)['gpudiff']
    card = f"""<div class="gpanel arrive2" style="left:1190px; top:300px; width:602px;">
<div class="card tight">
<p class="card-title">Few changes per pair</p>
<p class="sentence">The gain grows with the length: {g(100, 1):.1f}× on files of 100 lines, where the GPU never goes under 0.4 ms, {g(12800, 2):.1f}× on files of 12,800 lines.</p>
<p class="card-title">From about 2,500</p>
<p class="sentence">Every length falls on one curve: about 2× at 5,000 changed lines per pair, {min(g(6400, 80), g(12800, 40), g(25600, 20)):.1f} to {max(g(6400, 80), g(12800, 40), g(25600, 20)):.1f}× at 10,000, {g(25600, 40):.1f}× at 20,000, {g(25600, 80):.1f}× at 40,000.</p>
<p class="card-title">Why</p>
<p class="sentence">One pair is one warp, and its band must hold the changes: the more changes, the more pairs run again with a wider window.</p>
</div>
</div>
"""
    write('zoom', 'What limits the GPU on large diffs?',
          'Bit-parallel, all 63 cells: the GPU speed-up against the number of changed lines per pair.',
          '\n'.join(o),
          "Here is what sets the gain of the GPU for bit-parallel. Each point is one cell of the grid, coloured by file length, "
          "placed by the number of changed lines per pair. With few changes per pair, the gain grows with the length: "
          f"{g(100, 1):.1f} times on files of 100 lines, where the GPU never goes under 0.4 milliseconds, up to "
          f"{g(12800, 2):.1f} times on files of 12,800 lines. From about 2,500 changed lines per pair, every length falls on "
          f"the same curve: about 2 times at 5,000, 1.4 to 1.6 times at 10,000, and below 1 from 20,000, down to "
          f"{g(25600, 80):.1f} at 40,000. The reason: each pair is one warp, and its band must hold the changes; the more "
          "changes per pair, the more pairs leave the window and run again with a wider one. So the limit is not the "
          "length of the files, it is the number of changes in each pair.", extra=card)


def slides():
    curves('changes', 'What happens as the changes grow?',
           'Two file lengths, 200 pairs per point: only the share of changed lines differs.',
           ('Files of 400 lines', by_pct(400)), ('Files of 12,800 lines', by_pct(12800)),
           (0.7, 100), [1, 2, 5, 10, 20, 50, 100], lambda v: f'{v:g} %', 'Lines changed (log scale)',
           "First, the changes. Two lengths, 200 pairs per point, from 1 to 77 percent of the lines changed. On files of "
           f"400 lines, bit-parallel on the GPU is the fastest at every share. git grows "
           f"{t(400, 80)['xdiff'] / t(400, 1)['xdiff']:.0f} times from 1 to 77 percent, bit-parallel on the CPU only "
           f"{t(400, 80)['bpcpu'] / t(400, 1)['bpcpu']:.1f} times: its work follows the lines, not the changes. On files of "
           f"12,800 lines, git goes from {t(12800, 1)['xdiff']:.0f} milliseconds to {t(12800, 80)['xdiff'] / 1000:.1f} seconds. "
           "Myers on the GPU is slower than git with 1 or 2 percent changed and faster from 5 percent. Bit-parallel on the "
           f"GPU is {t(12800, 2)['bpcpu'] / t(12800, 2)['gpudiff']:.1f} times faster than on the CPU at 2 percent, and its "
           "lead shrinks as the changes grow, until the CPU wins at 77 percent.")
    curves('sizes', 'What happens as the files grow?',
           '200 pairs per point, all of one length: only the length of the files differs.',
           (f'Few changes (about {colpct(1):.0f} %)', by_len(1)), (f'Many changes (about {colpct(80):.0f} %)', by_len(80)),
           (70, 40000), [100, 400, 1600, 6400, 25600], lfmt, 'Lines per file (log scale)',
           "Now the length, from 100 to 25,600 lines. With few changes, the lead of bit-parallel on the GPU over the CPU "
           f"grows with the length, from {t(100, 1)['bpcpu'] / t(100, 1)['gpudiff']:.1f} to "
           f"{t(25600, 1)['bpcpu'] / t(25600, 1)['gpudiff']:.1f} times, while Myers on the GPU does the opposite: "
           f"{t(100, 1)['xdiff'] / t(100, 1)['gpudiff-myers']:.1f} times faster than git on short files, slower from 6,400 "
           "lines, because few changes leave most of its threads waiting. With many changes, bit-parallel on the GPU leads "
           f"up to 6,400 lines and loses beyond: {t(25600, 80)['bpcpu']:.0f} against {t(25600, 80)['gpudiff']:.0f} "
           "milliseconds at 25,600 lines. Myers on the GPU stays 2.5 to 6 times faster than git.")
    svg = '\n'.join([grid_svg(XL, 'Myers: git time ÷ GPU time', ratio_cells('xdiff', 'gpudiff-myers')),
                     grid_svg(XR, 'Bit-parallel: CPU time ÷ GPU time', ratio_cells('bpcpu', 'gpudiff'))])
    myl = [t(L, p)['gpudiff-myers'] / t(L, p)['xdiff'] for L in LENS for p in PCTS]
    bpl = [t(L, p)['gpudiff'] / t(L, p)['bpcpu'] for L in LENS for p in PCTS]
    small = [t(L, p)['bpcpu'] / t(L, p)['gpudiff'] for L in (100, 200) for p in PCTS]
    extra = (ring('L', 6, 8, 0, 1, '1', 1, 'axis') + ring('R', 7, 8, 5, 6, '2', 2) + ring('R', 0, 1, 0, 6, '3', 3, 'axis')
             + notes3([('1', 'Long files, few changes.', f'Few diagonals for the 32 threads of a warp, most wait: git is up to {max(myl):.1f}× faster.'),
                       ('2', 'The largest diffs.', f'Too many changes per pair for the window: pairs run again, wider, one warp each. Up to {max(bpl):.1f}× slower.'),
                       ('3', 'Files of 100 to 200 lines.', f'The GPU never goes under 0.4 ms: only {min(small):.1f} to {max(small):.1f}× over the CPU.')]))
    write('gpuwin', 'Where does the GPU pay off?',
          'Speed-up of the GPU for the same algorithm, 200 pairs per cell. Green: the GPU is faster, red: slower, '
          'orange frame: 1.2× apart or less.', svg,
          "The whole grid now. Each cell is the speed-up of the GPU for the same algorithm; green, the GPU is faster, red, "
          "slower. Myers on the GPU beats git almost everywhere, up to 6 times, except on long files with 1 or 2 percent "
          f"changed: few diagonals, most threads of the warp wait, and git is up to {max(myl):.1f} times faster. Bit-parallel "
          "on the GPU wins everywhere except the top right: files of 12,800 lines and more with 40 percent changed or more, "
          f"up to {max(bpl):.1f} times slower; the next slide shows why. And on files of 100 to 200 lines the GPU never "
          f"goes under 0.4 milliseconds, so it only gains {min(small):.1f} to {max(small):.1f} times.", extra)
    zoom_slide()
    rows4, w4 = best_cells(list(NAME))
    rows2, w2 = best_cells(['xdiff', 'bpcpu'])
    bg = [r for i, row in enumerate(w4) for j, (k, r) in enumerate(row) if i >= 2 and j <= 4]
    bc = [r for row in w4 for k, r in row if k == 'bpcpu']
    gt = [r for row in w2 for k, r in row if k == 'xdiff']
    bcpu = [r for row in w2 for k, r in row if k == 'bpcpu']
    svg = '\n'.join([legend_best(282), grid_svg(XL, 'With a GPU', rows4), grid_svg(XR, 'Without a GPU', rows2)])
    extra = (ring('L', 2, 8, 0, 4, '1', 1, 'axis') + ring('L', 8, 8, 5, 6, '2', 2) + ring('L', 7, 7, 6, 6, '', 2, 'left')
             + ring('R', 4, 8, 0, 1, '3', 3, 'axis')
             + notes3([('1', 'From 400 lines, up to 20 % changed.', f'Bit-parallel on the GPU, {min(bg):.1f} to {max(bg):.1f}× ahead. Under 400 lines, the GPU versions are level.'),
                       ('2', 'The largest diffs.', f'12,800 lines and more, 40 % changed and more: bit-parallel on the CPU, up to {max(bc):.1f}× ahead.'),
                       ('3', 'Without a GPU.', f'Bit-parallel on the CPU, up to {max(bcpu):.0f}× faster than git; git only on long files with 1 or 2 % changed.')]))
    write('choose', 'Which version should we use?',
          'The fastest version in each cell, and how many times faster it is than the second.', svg,
          "So which one should we use? Each cell shows the fastest version and how many times faster it is than the "
          f"second. With a GPU, bit-parallel on the GPU wins from 400 lines up to 20 percent changed, {min(bg):.1f} to "
          f"{max(bg):.1f} times ahead; under 400 lines all GPU versions are level. For the largest diffs, 12,800 lines and "
          f"more with 40 percent changed or more, bit-parallel on the CPU is faster, up to {max(bc):.1f} times. Without a "
          f"GPU, bit-parallel on the CPU is the choice, up to {max(bcpu):.0f} times faster than git; git only keeps long "
          f"files with 1 or 2 percent changed, up to {max(gt):.1f} times, because its work follows the changes.", extra)


def data_slide():
    """The grid itself: lengths x shares, 200 pairs per cell."""
    x0, y0, cw, ch = 330, 330, 70, 46
    nr, nc = len(LENS), len(PCTS)
    o = []
    for r in range(nr):
        y = y0 + (nr - 1 - r) * ch
        for c in range(nc):
            o.append(f'<rect x="{x0 + c * cw}" y="{y}" width="{cw}" height="{ch}" fill="#eaf4fe" stroke="#ffffff" stroke-width="3"/>')
            o.append(f'<text x="{x0 + c * cw + cw / 2}" y="{y + ch / 2 + 7}" text-anchor="middle" font-size="18" fill="#5f6473">200</text>')
        o.append(f'<text x="{x0 - 12}" y="{y + ch / 2 + 8}" text-anchor="end" font-size="22" fill="#5f6473">{lfmt(LENS[r])}</text>')
    for c, p in enumerate(PCTS):
        o.append(f'<text x="{x0 + c * cw + cw / 2}" y="{y0 + nr * ch + 32}" text-anchor="middle" font-size="22" fill="#5f6473">{p} %</text>')
    o.append(f'<text x="{x0 + nc * cw / 2}" y="{y0 + nr * ch + 70}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines changed</text>')
    o.append(f'<text transform="translate({x0 - 100} {y0 + nr * ch / 2}) rotate(-90)" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines per file</text>')
    open(f'{proj}/slides/data.html', 'w').write(f'''<section id="data" class="content">
<p class="chapter">{CHAP}</p>
<p class="title">Which file pairs do we diff?</p>
<p class="ginfo" style="left:128px; top:214px; width:1664px;">A grid of {nr} file lengths × {nc} shares of changed lines; each cell holds 200 file pairs.</p>
<svg class="garrows arrive" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="The grid of inputs: 9 lengths by 7 shares of changed lines, 200 pairs per cell.">
{chr(10).join(o)}
</svg>
<div class="gpanel arrive2" style="left:1000px; top:330px; width:792px;">
<div class="card tight">
<p class="card-title">Real lines</p>
<p class="sentence">The old files of git’s last 1,000 commits, put end to end and cut into files of <b>exactly</b> 100, 200 … 25,600 lines.</p>
<p class="card-title">Real edits</p>
<p class="sentence">Each file rewritten with git’s own hunks until 1 to 80 % of its lines change: <b>the same old files</b> in every column.</p>
<p class="card-title">Same weight everywhere</p>
<p class="sentence">All 200 pairs of a cell have the same length and the same share of changes: {nr * nc} inputs, {nr * nc * 200:,} pairs.</p>
</div>
</div>
<div class="pageno"></div>
<aside>Our inputs form a grid. We took the old files of git's last 1,000 commits, put them end to end, and cut them into files of exactly 100 lines, 200, 400, and so on up to 25,600 lines. Then we rewrote each file with git's own hunks until 1, 2, 5, 10, 20, 40 or 80 percent of its lines change, always starting from the same old files. Each cell holds 200 pairs of the same length with the same share of changes, so no single file can weigh more than the others: 63 inputs, 12,600 pairs. Along a row only the changes differ; along a column only the length.</aside>
</section>
''')


if __name__ == '__main__':
    missing = [nm(L, p) for L in LENS for p in PCTS if len(T.get(nm(L, p), {})) < 4]
    if missing:
        print('missing:', missing)
        sys.exit(1)
    for L in LENS:
        for p in PCTS:
            assert S[nm(L, p)]['pairs'] == 200 and S[nm(L, p)]['median'] == L, nm(L, p)
    data_slide()
    slides()
    short = {'xdiff': 'git', 'gpudiff-myers': 'MG', 'bpcpu': 'BC', 'gpudiff': 'BG'}
    for k in NAME:
        table(f'{NAME[k]} ms', lambda L, p: t(L, p)[k], lambda v: f'{v:.3g}')
    table('Myers: git / Myers GPU', lambda L, p: t(L, p)['xdiff'] / t(L, p)['gpudiff-myers'], lambda v: f'{v:.2f}')
    table('Bit-parallel: CPU / GPU', lambda L, p: t(L, p)['bpcpu'] / t(L, p)['gpudiff'], lambda v: f'{v:.2f}')
    table('Algorithm on CPU: git / BP CPU', lambda L, p: t(L, p)['xdiff'] / t(L, p)['bpcpu'], lambda v: f'{v:.2f}')
    _, w4 = best_cells(list(NAME))
    table('Fastest of four', lambda L, p: w4[LENS.index(L)][PCTS.index(p)], lambda v: f'{short[v[0]]} {v[1]:.2f}')
    _, w2 = best_cells(['xdiff', 'bpcpu'])
    table('Fastest on the CPU', lambda L, p: w2[LENS.index(L)][PCTS.index(p)], lambda v: f'{short[v[0]]} {v[1]:.2f}')
    print('pct per column', [round(colpct(p), 1) for p in PCTS])
