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
GREEN, RED, WARN = '#15803d', '#b91c1c', '#b45309'
HUE = {'gpudiff': '#5b21b6', 'bpcpu': '#0f766e', 'gpudiff-myers': '#1e40af', 'xdiff': '#57534e'}   # one hue per version
TOPLEAD = 5.0   # a lead of 5x or more gets the full hue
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


def grid_svg(x0, title, cells, CW=CW, CH=CH, Y0=Y0, fs=22):
    """cells[r][c] = (fill, text colour, text); r = length index, c = share index."""
    nr, nc = len(LENS), len(PCTS)
    o = [f'<text x="{x0 + nc * CW / 2}" y="{Y0 - 20}" text-anchor="middle" font-size="28" font-weight="700" fill="#000">{title}</text>'] if title else []
    for r in range(nr):
        y = Y0 + (nr - 1 - r) * CH
        for c in range(nc):
            fill, tc, txt = cells[r][c]
            x = x0 + c * CW
            o.append(f'<rect x="{x}" y="{y}" width="{CW}" height="{CH}" fill="{fill}" stroke="#ffffff" stroke-width="3"/>')
            o.append(f'<text x="{x + CW / 2}" y="{y + CH / 2 + fs * 0.36:.0f}" text-anchor="middle" font-size="{fs}" font-weight="700" fill="{tc}">{txt}</text>')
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
            a = 0.12 + 0.88 * min(1, abs(math.log10(r)))   # the deeper, the larger the gap
            row.append((mix(GREEN if r >= 1 else RED, a), '#ffffff' if a > 0.55 else '#000000', fx(r)))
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
            a = 0.3 + 0.7 * min(1, math.log(r) / math.log(TOPLEAD))   # the deeper, the larger the lead
            row.append((mix(HUE[o[0]], a), '#ffffff' if a > 0.5 else '#000000', fx(r)))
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


def legend_best(y, x=300, keys=('gpudiff', 'bpcpu', 'gpudiff-myers', 'xdiff')):
    o = []
    for k in keys:
        for i, a in enumerate((0.22, 0.6, 1.0)):   # light to deep: small to large lead
            o.append(f'<rect x="{x + i * 18}" y="{y - 14}" width="18" height="28" fill="{mix(HUE[k], a)}"/>')
        x += 26
        o.append(f'<text x="{x + 40}" y="{y + 9}" font-size="24" font-weight="600" fill="#000">{NAME[k]}</text>')
        x += 300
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


def anim(sid, title, lead, steps, step_title, xdom, xticks, xfmt, xlabel, notes):
    """One plot, one layer per step (the first shown on arrival, the others one per click). Each layer is
    opaque over the plot, so the newest hides the older ones; it also draws the step before it, faint."""
    PX, PY, PW, PH = 330, 400, 1000, 450
    ylo, yhi = 0.1, 100000

    def X(v):
        return PX + (lg(v) - lg(xdom[0])) / (lg(xdom[1]) - lg(xdom[0])) * PW

    def Y(v):
        return PY + PH - (lg(v) - lg(ylo)) / (lg(yhi) - lg(ylo)) * PH

    def layer(i):
        label, ser, _ = steps[i]
        o = [f'<rect x="128" y="335" width="1664" height="610" fill="#ffffff"/>',
             f'<text x="{PX + PW / 2}" y="{PY - 24}" text-anchor="middle" font-size="30" font-weight="700" fill="#000">{label}</text>']
        d = ylo
        while d <= yhi * 1.001:
            o.append(f'<line x1="{PX}" y1="{Y(d):.1f}" x2="{PX + PW}" y2="{Y(d):.1f}" stroke="{"#5f6473" if d == ylo else "#e3e6f0"}" stroke-width="2"/>')
            o.append(f'<text x="{PX - 12}" y="{Y(d) + 8:.1f}" text-anchor="end" font-size="24" fill="#5f6473">{ytick(d)}</text>')
            d *= 10
        o.append(f'<text transform="translate({PX - 130} {PY + PH / 2}) rotate(-90)" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Time (log scale)</text>')
        for tk in xticks:
            o.append(f'<line x1="{X(tk):.1f}" y1="{PY + PH}" x2="{X(tk):.1f}" y2="{PY + PH + 10}" stroke="#5f6473" stroke-width="2"/>')
            o.append(f'<text x="{X(tk):.1f}" y="{PY + PH + 40}" text-anchor="middle" font-size="24" fill="#5f6473">{xfmt(tk)}</text>')
        o.append(f'<text x="{PX + PW / 2}" y="{PY + PH + 82}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">{xlabel}</text>')
        if i:   # the step before, faint: how far the curves moved
            for key, col, cpu in TOOLS:
                path = ' '.join(f'{X(x):.1f},{Y(y):.1f}' for x, y in steps[i - 1][1][key])
                dash = ' stroke-dasharray="12 8"' if cpu else ''
                o.append(f'<polyline points="{path}" fill="none" stroke="{col}" stroke-width="3" opacity="0.22"{dash}/>')
        for key, col, cpu in TOOLS:
            pts = ser[key]
            path = ' '.join(f'{X(x):.1f},{Y(y):.1f}' for x, y in pts)
            dash = ' stroke-dasharray="12 8"' if cpu else ''
            o.append(f'<polyline points="{path}" fill="none" stroke="{col}" stroke-width="4"{dash}/>')
            for x, y in pts:
                o.append(f'<circle cx="{X(x):.1f}" cy="{Y(y):.1f}" r="8" fill="{"#ffffff" if cpu else col}" stroke="{col}" stroke-width="4"/>')
        # where we are among the steps
        IX, IY, IH = 1500, PY - 4, 44
        o.append(f'<text x="{IX}" y="{IY - 24}" font-size="26" font-weight="700" fill="#000">{step_title}</text>')
        for j in range(len(steps)):
            y = IY + j * IH
            if j == i:
                o.append(f'<rect x="{IX}" y="{y}" width="230" height="{IH - 8}" rx="6" fill="#156082"/>')
                o.append(f'<text x="{IX + 16}" y="{y + 27}" font-size="24" font-weight="700" fill="#ffffff">{steps[j][2]}</text>')
            else:
                o.append(f'<text x="{IX + 16}" y="{y + 27}" font-size="24" fill="{"#5f6473" if j < i else "#b8bcc8"}">{steps[j][2]}</text>')
        return '\n'.join(o)

    body = [f'<svg class="garrows arrive" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="Legend: the four versions.">\n{legend_svg(250, 296)}\n</svg>',
            f'<svg class="garrows arrive" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="{title} {steps[0][0]}: time of the four versions, log scales.">\n{layer(0)}\n</svg>']
    for i in range(1, len(steps)):
        body.append(f'<svg class="garrows fragment" data-fragment-index="{i}" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="{steps[i][0]}: time of the four versions.">\n{layer(i)}\n</svg>')
    open(f'{proj}/slides/{sid}.html', 'w').write(f'''<section id="{sid}" class="content">
<p class="chapter">{CHAP}</p>
<p class="title">{title}</p>
<p class="ginfo" style="left:128px; top:214px; width:1664px;">{lead}</p>
{chr(10).join(body)}
<div class="pageno"></div>
<aside>{notes}</aside>
</section>
''')


def by_pct(L):
    return (f'Files of {L:,} lines', {k: [(S[nm(L, p)]['pct'], t(L, p)[k]) for p in PCTS] for k, _, _ in TOOLS}, f'{L:,} lines')


def by_len(p):
    return (f'About {colpct(p):.0f} % of the lines changed', {k: [(L, t(L, p)[k]) for L in LENS] for k, _, _ in TOOLS}, f'{p} %')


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
    def bpr(L, p): return t(L, p)['bpcpu'] / t(L, p)['gpudiff']
    def myr(L, p): return t(L, p)['xdiff'] / t(L, p)['gpudiff-myers']
    t100 = [t(100, p)[k] for p in PCTS for k in NAME]
    anim('changes', 'What happens as the changes grow?',
         '200 pairs per point. Each click doubles the length of the files, from 100 to 25,600 lines; faint: the step before.',
         [by_pct(L) for L in LENS], 'Lines per file',
         (0.7, 100), [1, 2, 5, 10, 20, 50, 100], lambda v: f'{v:g} %', 'Lines changed (log scale)',
         "Time against the share of changed lines, one file length per click, from 100 to 25,600 lines; the faint "
         f"lines are the step before. On files of 100 lines the four versions take {min(t100):.2f} to {max(t100):.1f} "
         "milliseconds, and the GPU versions sit near their floor of about 0.4 milliseconds. As the files grow, every "
         "curve rises, but not the same way. git and Myers on the GPU climb with the changes: on files of 12,800 lines "
         f"git goes from {t(12800, 1)['xdiff']:.0f} milliseconds at 1 percent to {t(12800, 80)['xdiff'] / 1000:.1f} "
         "seconds at 77 percent. Bit-parallel on the CPU grows far less: at the same length, "
         f"{max(t(12800, p)['bpcpu'] for p in PCTS) / t(12800, 1)['bpcpu']:.1f} times at most, because its work follows the lines. "
         "Bit-parallel on the GPU is the lowest curve from 400 lines on; from 12,800 lines its right end bends up and "
         "crosses bit-parallel on the CPU at the largest shares.")
    anim('sizes', 'What happens as the files grow?',
         '200 pairs per point. Each click raises the share of changed lines, from 1 to 80 %; faint: the step before.',
         [by_len(p) for p in PCTS], 'Lines changed',
         (70, 40000), [100, 400, 1600, 6400, 25600], lfmt, 'Lines per file (log scale)',
         "Now the other way: time against the length of the files, one share of changed lines per click. With 1 percent "
         "changed, bit-parallel on the GPU is the lowest from 400 lines on, and Myers on the GPU rises above git from "
         "6,400 lines: few changes leave most threads of its warp waiting. As the share grows, git and Myers on the GPU "
         "move up, and Myers on the GPU drops below git; bit-parallel on the CPU moves far less; bit-parallel on the "
         "GPU bends up on the longest files, until it ends above bit-parallel on the CPU: at 25,600 lines from 40 "
         "percent, at 12,800 lines too at 80 percent.")
    algo_slide()
    svg = '\n'.join([grid_svg(XL, 'Myers: git time ÷ GPU time', ratio_cells('xdiff', 'gpudiff-myers')),
                     grid_svg(XR, 'Bit-parallel: CPU time ÷ GPU time', ratio_cells('bpcpu', 'gpudiff'))])
    myl = [1 / myr(L, p) for L in LENS for p in PCTS]
    bpl = [1 / bpr(L, p) for L in LENS for p in PCTS]
    small = [bpr(L, p) for L in (100, 200) for p in PCTS]
    write('gpuwin', 'Where does the GPU pay off?',
          'Speed-up of the GPU for the same algorithm, 200 pairs per cell. Green: the GPU is faster, red: slower; '
          'the deeper the colour, the larger the gap.', svg,
          "The whole grid now. Each cell is the speed-up of the GPU for the same algorithm; green, the GPU is faster, red, "
          f"slower. Myers on the GPU beats git almost everywhere, up to {max(myr(L, p) for L in LENS for p in PCTS):.0f} "
          "times, except on long files with 1 or 2 percent changed: few diagonals, most threads of the warp wait, and git "
          f"is up to {max(myl):.1f} times faster. Bit-parallel on the GPU wins everywhere except three cells in the top "
          "right corner, 12,800 lines with 80 percent changed and 25,600 lines with 40 or 80 percent, up to "
          f"{max(bpl):.1f} times slower. On files of 100 to 200 lines it gains only {min(small):.1f} to "
          f"{max(small):.1f} times: the GPU never goes under about 0.4 milliseconds.")
    rows4, w4 = best_cells(list(NAME))
    mid = [r for i, row in enumerate(w4) for j, (k, r) in enumerate(row) if LENS[i] >= 400 and PCTS[j] <= 20]
    assert all(k == 'gpudiff' for i, row in enumerate(w4) for j, (k, r) in enumerate(row) if LENS[i] >= 400 and PCTS[j] <= 20)
    bc = [r for row in w4 for k, r in row if k == 'bpcpu']
    mg = [r for row in w4 for k, r in row if k == 'gpudiff-myers']
    CW2, CH2, Y02 = 150, 52, 350
    x0 = (1920 - 7 * CW2) // 2 + 40
    winners = [k for k in ('gpudiff', 'bpcpu', 'gpudiff-myers', 'xdiff') if any(w == k for row in w4 for w, _ in row)]
    svg = '\n'.join([legend_best(296, 1000 - (300 * (len(winners) - 1) + 240) // 2, winners), grid_svg(x0, '', rows4, CW2, CH2, Y02, 26)])
    real_slide(w4)
    write('choose', 'Which version should we use?',
          'The fastest of the four versions in each cell, and how many times faster it is than the second.', svg,
          "So which one should we use? Each cell shows the fastest of the four versions and how many times faster it is "
          "than the second. Bit-parallel on the GPU takes the middle of the grid: from 400 lines on and up to 20 percent "
          f"changed it is {min(mid):.1f} to {max(mid):.1f} times ahead. On the smallest files the GPU versions are level: "
          f"Myers on the GPU wins some cells, by {min(mg):.2f} to {max(mg):.2f} times. The largest diffs go to bit-parallel "
          f"on the CPU, up to {max(bc):.1f} times ahead: too many changes per pair for the window of one warp.")


def algo_slide():
    """Bit-parallel against Myers on the same device."""
    def r(a, b): return [t(L, p)[a] / t(L, p)[b] for L in LENS for p in PCTS]
    cpu, gpu = r('xdiff', 'bpcpu'), r('gpudiff-myers', 'gpudiff')
    svg = '\n'.join([grid_svg(XL, 'On the CPU: git time ÷ bit-parallel time', ratio_cells('xdiff', 'bpcpu')),
                     grid_svg(XR, 'On the GPU: Myers time ÷ bit-parallel time', ratio_cells('gpudiff-myers', 'gpudiff'))])
    cpu_lose = sorted({LENS[i // len(PCTS)] for i, v in enumerate(cpu) if v < 1})
    write('algo', 'Which algorithm is faster?',
          'Speed-up of bit-parallel over Myers on the same device, 200 pairs per cell. Green: bit-parallel is faster, '
          'red: Myers; the deeper, the larger the gap.', svg,
          "First, the algorithms, each on the same device. Each cell is how many times faster bit-parallel is than Myers; "
          f"green, bit-parallel wins, red, Myers wins. On the CPU, bit-parallel wins {sum(v > 1 for v in cpu)} of the "
          f"{len(cpu)} cells, up to {max(cpu):.0f} times with many changes, because its work follows the lines and not the "
          f"changes; git keeps the long files with 1 or 2 percent changed, up to {1 / min(cpu):.1f} times. On the GPU, "
          f"bit-parallel wins {sum(v > 1 for v in gpu)} of the {len(gpu)} cells, up to {max(gpu):.0f} times, and Myers "
          f"keeps {len(gpu) - sum(v > 1 for v in gpu)}, by up to {1 / min(gpu):.1f} times.")


REAL_OUT = 'results/batch-951296.out'   # scripts/real_cells.py on real/git-log (2,336 changed files)


def real_slide(w4):
    """Where the files changed by real commits fall on the grid, coloured by the fastest version there."""
    lines = open(REAL_OUT).read().split('\n')
    head = lines[0].split('\t')
    info = dict(zip(head[0::2], (int(x) for x in head[1::2])))
    cnt = {}
    for ln in lines[2:2 + len(LENS)]:
        f = ln.split('\t')
        cnt[int(f[0])] = [int(x) for x in f[1:]]
    tot = sum(sum(v) for v in cnt.values())
    assert tot == info['pairs'] - info['identical']
    rows = []
    for i, L in enumerate(LENS):
        row = []
        for j, p in enumerate(PCTS):
            c = cnt[L][j]
            if not c:
                row.append(('#f4f5f8', '#000000', ''))
                continue
            share = 100 * c / tot
            a = 0.22 + 0.78 * min(1, math.log10(1 + share) / math.log10(1 + 15))   # deeper: more real files
            row.append((mix(HUE[w4[i][j][0]], a), '#ffffff' if a > 0.5 else '#000000',
                        f'{share:.0f} %' if share >= 0.5 else '&lt;1 %'))
        rows.append(row)
    few = sum(cnt[L][j] for L in LENS for j in range(2)) / tot
    short = sum(sum(cnt[L]) for L in LENS if L <= 3200) / tot
    win = {}
    for i, L in enumerate(LENS):
        for j in range(len(PCTS)):
            win[w4[i][j][0]] = win.get(w4[i][j][0], 0) + cnt[L][j]
    CW2, CH2, Y02 = 150, 52, 350
    x0 = (1920 - 7 * CW2) // 2 + 40
    keys = [k for k in ('gpudiff', 'bpcpu', 'gpudiff-myers', 'xdiff') if win.get(k)]
    svg = '\n'.join([legend_best(296, 1000 - (300 * (len(keys) - 1) + 266) // 2, keys), grid_svg(x0, '', rows, CW2, CH2, Y02, 26)])
    ws = ', '.join(f"{NAME[k].lower() if k != 'xdiff' else 'git'} {100 * v / tot:.0f} percent" for k, v in sorted(win.items(), key=lambda kv: -kv[1]) if v)
    write('real', 'Where do real changes fall?',
          f'The {tot:,} files changed by git’s last 1,000 commits, in the cell of nearest length and share of changed lines; '
          'colour: the fastest version there.', svg,
          f"Finally, where do real changes fall? We took the {tot:,} files changed by git's last 1,000 commits and put each "
          "in the cell of nearest length and share of changed lines; the colour is the fastest version of the previous "
          f"slide, the number is the share of the files. {100 * few:.0f} percent of them have 2 percent of their lines "
          f"changed or less, and {100 * short:.0f} percent have 3,200 lines or less ({info['old<100']} files under 100 lines "
          f"are in the bottom row, {info['old>25600']} over 25,600 in the top row). Fastest version by share of real files: "
          f"{ws}. So real commits sit in the corner where the GPU gains least, and never in the corner where it loses.")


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
