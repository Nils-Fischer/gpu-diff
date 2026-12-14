"""Analysis slides from the grid of length bins x share of changed lines.
Usage: python3 build_analysis.py PROJECT_DIR RESULT_DIR...

Inputs grid/bins/size-tPP-B: 155 pairs whose old file length is in bin B
(the same pairs in every row), rewritten so that about PP % of the lines change.
Times: best of the 5 rounds of each tool.
  gpuwin: speed-up of the GPU over the CPU, for each algorithm (two maps);
  choose: the fastest version in each cell, with and without a GPU (two maps).
Prints the tables it draws."""
import math
import sys

proj, dirs = sys.argv[1], sys.argv[2:]
T, S = {}, {}
for d in dirs:
    for line in open(f'{d}/times.tsv').read().split('\n')[1:]:
        if line:
            f = line.split('\t')
            v = min(float(x) for x in f[4].split())   # best of the rounds (of every job that measured it)
            row = T.setdefault(f[0], {}); row[f[1]] = min(v, row.get(f[1], v))
    for line in open(f'{d}/stats.tsv').read().split('\n')[1:]:
        if line and not line.startswith('input'):
            f = line.split('\t')
            S[f[0]] = {'pairs': int(f[1]), 'median': float(f[2]), 'max': int(f[3]), 'pct': float(f[5])}

PCT = ['01', '02', '05', '10', '20', '35', '50', '65', '80']
BINS = ['0250', '0500', '1000', '2000', '4000', 'max']
BLAB = ['≤ 250', '250–500', '500–1k', '1k–2k', '2k–4k', '> 4k']
NAME = {'xdiff': 'Myers CPU (git)', 'gpudiff-myers': 'Myers GPU', 'bpcpu': 'Bit-parallel CPU', 'gpudiff': 'Bit-parallel GPU'}


def cell(p, b):
    return T[f'grid/bins/size-t{p}-{b}']


def rowpct(p):  # measured share of changed lines of a row, mean over its bins
    return sum(S[f'grid/bins/size-t{p}-{b}']['pct'] for b in BINS) / len(BINS)


def mix(hexcol, a):  # hexcol over white with opacity a
    c = [int(hexcol[i:i + 2], 16) for i in (1, 3, 5)]
    return '#' + ''.join(f'{round(255 + (x - 255) * a):02x}' for x in c)


CLOSE = 1.2   # a gap of 1.2x or less, as printed, gets an orange frame
GREEN, RED, WARN = '#15803d', '#b91c1c', '#b45309'
STYLE = {'gpudiff': ('#6d28d9', '#ffffff'), 'bpcpu': ('#ddd0fb', '#000000'),
         'gpudiff-myers': ('#5f6473', '#ffffff'), 'xdiff': ('#c3c7d0', '#000000')}


def grid_svg(x0, y0, cw, ch, title, cells, ids=None):
    """cells[r][c] = (fill, text colour, text, close); row 0 is the bottom row (1 %)."""
    o = [f'<text x="{x0 + 3 * cw}" y="{y0 - 20}" text-anchor="middle" font-size="28" font-weight="700" fill="#000">{title}</text>']
    nr = len(cells)
    for r, row in enumerate(cells):
        y = y0 + (nr - 1 - r) * ch
        for c, (fill, tc, txt, close) in enumerate(row):
            x = x0 + c * cw
            o.append(f'<rect x="{x}" y="{y}" width="{cw}" height="{ch}" fill="{fill}" stroke="#ffffff" stroke-width="3"/>')
            if close:
                o.append(f'<rect x="{x + 4}" y="{y + 4}" width="{cw - 8}" height="{ch - 8}" fill="none" stroke="{WARN}" stroke-width="4"/>')
            o.append(f'<text x="{x + cw / 2}" y="{y + ch / 2 + 9}" text-anchor="middle" font-size="24" font-weight="700" fill="{tc}">{txt}</text>')
        o.append(f'<text x="{x0 - 14}" y="{y + ch / 2 + 8}" text-anchor="end" font-size="22" fill="#5f6473">{rowpct(PCT[r]):.0f} %</text>')
    for c, lab in enumerate(BLAB):
        o.append(f'<text x="{x0 + c * cw + cw / 2}" y="{y0 + nr * ch + 34}" text-anchor="middle" font-size="22" fill="#5f6473">{lab}</text>')
    o.append(f'<text x="{x0 + 3 * cw}" y="{y0 + nr * ch + 74}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines per file</text>')
    o.append(f'<text transform="translate({x0 - 92} {y0 + nr * ch / 2}) rotate(-90)" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Lines changed</text>')
    return '\n'.join(o)


def fx(r):
    return f'{r:.1f}×' if r < 9.95 else f'{r:.0f}×'


def ratio_cells(cpu, gpu):
    rows = []
    for p in PCT:
        row = []
        for b in BINS:
            t = cell(p, b)
            r = t[cpu] / t[gpu]
            if round(r, 1) > CLOSE:
                a = 0.18 + 0.82 * min(1, math.log10(r) / math.log10(10))
                row.append((mix(GREEN, a), '#ffffff' if a > 0.55 else '#000000', fx(r), False))
            elif round(1 / r, 1) > CLOSE:
                a = 0.18 + 0.82 * min(1, -math.log10(r) / math.log10(10))
                row.append((mix(RED, a), '#ffffff' if a > 0.55 else '#000000', fx(r), False))
            else:
                row.append(('#ffffff', '#000000', fx(r), True))
        rows.append(row)
    return rows


def best_cells(tools):
    rows, win = [], []
    for p in PCT:
        row, wr = [], []
        for b in BINS:
            t = cell(p, b)
            o = sorted(tools, key=lambda k: t[k])
            r = t[o[1]] / t[o[0]]
            fill, tc = STYLE[o[0]]
            row.append((fill, tc, fx(r), round(r, 1) <= CLOSE))
            wr.append((o[0], r))
        rows.append(row)
        win.append(wr)
    return rows, win


CW, CH, Y0, XL, XR = 104, 46, 350, 290, 1120


def ring(side, r0, r1, c0, c1, num, idx, pos='right'):
    """An orange frame around rows r0..r1 and columns c0..c1 of a map (row 0 = 1 %), with its number
    to the right of the frame or above it."""
    x0 = (XL if side == 'L' else XR) + c0 * CW - 6
    y0 = Y0 + (len(PCT) - 1 - r1) * CH - 6
    w, h = (c1 - c0 + 1) * CW + 12, (r1 - r0 + 1) * CH + 12
    nx, ny = (x0 + w + 10, y0 - 2) if pos == 'right' else (x0, y0 - 42)
    return (f'<div class="gring fragment" data-fragment-index="{idx}" style="left:{x0}px; top:{y0}px; width:{w}px; height:{h}px; border-color:{WARN};"></div>\n'
            f'<p class="gnote fragment" data-fragment-index="{idx}" style="left:{nx}px; top:{ny}px; width:36px; font-size:30px; font-weight:800; color:{WARN};">{num}</p>\n')


def notes3(items):
    """Three explanations under the maps, one per click: (num, bold, text)."""
    o = []
    for i, (num, bold, text) in enumerate(items):
        o.append(f'<p class="gnote fragment" data-fragment-index="{i + 1}" style="left:{128 + i * 568}px; top:862px; width:530px;">'
                 f'<b style="color:{WARN};">{num}</b>&nbsp; <b>{bold}</b> {text}</p>\n')
    return ''.join(o)


def write(sid, title, lead, svg, notes, extra=''):
    open(f'{proj}/slides/{sid}.html', 'w').write(f'''<section id="{sid}" class="content">
<p class="chapter">4 – ANALYSIS</p>
<p class="title">{title}</p>
<p class="ginfo" style="left:128px; top:214px; width:1664px;">{lead}</p>
<svg class="garrows arrive" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="{title}">
{svg}
</svg>
{extra}<div class="pageno"></div>
<aside>{notes}</aside>
</section>
''')


def table(label, rows, fmt):
    print(label)
    print('pct\t' + '\t'.join(BLAB))
    for p, row in zip(PCT, rows):
        print(f'{rowpct(p):.1f}\t' + '\t'.join(fmt(v) for v in row))


if __name__ == '__main__':
    for p in PCT:
        for b in BINS:
            n = f'grid/bins/size-t{p}-{b}'
            assert S[n]['pairs'] == 155 and len(T[n]) == 4, n
    table('Myers: git / Myers GPU', [[cell(p, b)['xdiff'] / cell(p, b)['gpudiff-myers'] for b in BINS] for p in PCT], lambda v: f'{v:.2f}')
    table('Bit-parallel: CPU / GPU', [[cell(p, b)['bpcpu'] / cell(p, b)['gpudiff'] for b in BINS] for p in PCT], lambda v: f'{v:.2f}')
    _, w4 = best_cells(list(NAME))
    table('Fastest of four (runner-up / winner)', w4, lambda v: f"{ {'xdiff':'git','gpudiff-myers':'MG','bpcpu':'BC','gpudiff':'BG'}[v[0]]} {v[1]:.2f}")
    _, w2 = best_cells(['xdiff', 'bpcpu'])
    table('Fastest on the CPU', w2, lambda v: f"{ {'xdiff':'git','gpudiff-myers':'MG','bpcpu':'BC','gpudiff':'BG'}[v[0]]} {v[1]:.2f}")
    table('BP GPU ms', [[cell(p, b)['gpudiff'] for b in BINS] for p in PCT], lambda v: f'{v:.3g}')
    table('BP CPU ms', [[cell(p, b)['bpcpu'] for b in BINS] for p in PCT], lambda v: f'{v:.3g}')
    table('git ms', [[cell(p, b)['xdiff'] for b in BINS] for p in PCT], lambda v: f'{v:.3g}')
    table('Myers GPU ms', [[cell(p, b)['gpudiff-myers'] for b in BINS] for p in PCT], lambda v: f'{v:.3g}')


def legend_best(y):
    o, x = [], 290
    for k in ('gpudiff', 'bpcpu', 'gpudiff-myers', 'xdiff'):
        fill, _ = STYLE[k]
        o.append(f'<rect x="{x}" y="{y - 14}" width="28" height="28" fill="{fill}" stroke="#5f6473" stroke-width="1"/>')
        o.append(f'<text x="{x + 40}" y="{y + 9}" font-size="24" font-weight="600" fill="#000">{NAME[k]}</text>')
        x += 300
    o.append(f'<rect x="{x}" y="{y - 14}" width="28" height="28" fill="#ffffff" stroke="{WARN}" stroke-width="4"/>')
    o.append(f'<text x="{x + 40}" y="{y + 9}" font-size="24" font-weight="600" fill="#000">1.2× ahead or less</text>')
    return '\n'.join(o)


def slides(text):
    """text: the words that depend on the numbers, read from the tables."""
    svg = '\n'.join([grid_svg(XL, Y0, CW, CH, 'Myers: git time ÷ GPU time', ratio_cells('xdiff', 'gpudiff-myers')),
                     grid_svg(XR, Y0, CW, CH, 'Bit-parallel: CPU time ÷ GPU time', ratio_cells('bpcpu', 'gpudiff'))])
    extra = ''.join(ring(*r) for r in text['gpuwin_rings']) + notes3(text['gpuwin_notes'])
    write('gpuwin', 'Where does the GPU pay off?',
          'Speed-up of the GPU for the same algorithm, 155 pairs per cell. Green: the GPU is faster, red: slower, '
          'orange frame: 1.2× apart or less.', svg, text['gpuwin_aside'], extra)
    svg = '\n'.join([legend_best(282),
                     grid_svg(XL, Y0, CW, CH, 'With a GPU', best_cells(list(NAME))[0]),
                     grid_svg(XR, Y0, CW, CH, 'Without a GPU', best_cells(['xdiff', 'bpcpu'])[0])])
    extra = ''.join(ring(*r) for r in text['choose_rings']) + notes3(text['choose_notes'])
    write('choose', 'Which version should we use?',
          'The fastest version in each cell, and how many times faster it is than the second.', svg,
          text['choose_aside'], extra)


TEXT = {
    'gpuwin_rings': [('L', 0, 1, 4, 5, '1', 1), ('R', 4, 8, 5, 5, '2', 2), ('R', 0, 8, 0, 0, '3', 3, 'top')],
    'gpuwin_notes': [
        ('1', 'Long files, few changes.', 'Myers spreads its diagonals over the 32 threads of a warp: few changes, few '
         'diagonals, most threads wait. git is up to 2.6× faster.'),
        ('2', 'Over 4,000 lines, from 20 % changed.', 'The band leaves the window: these pairs run again, wider, one '
         'warp each. Up to 3.3× slower than the CPU.'),
        ('3', 'Under 250 lines.', 'Bit-parallel on the GPU never goes under 0.37 ms: allocation, copies, launches. '
         'Only 1.3 to 1.5× over the CPU.')],
    'gpuwin_aside': (
        "Now the whole picture: six file lengths, nine shares of changed lines, 155 pairs in each cell, the same pairs in "
        "every row. Each cell is the speed-up of the GPU for the same algorithm. Green, the GPU is faster; red, slower. "
        "Myers on the GPU wins almost everywhere, up to 5 times, but not on long files with few changes: it spreads the "
        "diagonals over the 32 threads of a warp, and with few changes most threads have nothing to do, so git is up to "
        "2.6 times faster. Bit-parallel on the GPU wins 1.2 to 4.3 times everywhere except the top right: files over 4,000 "
        "lines with 20 percent or more changed, where the band leaves the window, the pairs run again with a wider one, "
        "and the GPU is up to 3.3 times slower. And on files under 250 lines there is almost nothing to gain: the GPU "
        "never goes under about 0.4 milliseconds."),
    'choose_rings': [('L', 0, 1, 0, 5, '1', 1), ('L', 4, 8, 5, 5, '2', 2), ('R', 0, 0, 4, 5, '3', 3)],
    'choose_notes': [
        ('1', 'Commits (about 1 % changed).', 'Bit-parallel on the GPU, 1.4 to 4.3× ahead from 500 lines. One pair '
         'alone: git on one core, 0.15 ms against 0.40.'),
        ('2', 'Long files rewritten.', 'Over 4,000 lines and from 20 % changed: bit-parallel on the CPU, up to 3.3× '
         'ahead.'),
        ('3', 'Without a GPU.', 'Bit-parallel on the CPU, up to 69× faster than git; git only for long files with '
         'about 1 % changed.')],
    'choose_aside': (
        "So which one should we use? Each cell shows the fastest version and how many times faster it is than the second. "
        "With a GPU, bit-parallel on the GPU wins almost everywhere. For commits, about 1 percent of the lines changed as "
        "in git's own history, it is 1.4 to 4.3 times ahead from 500 lines on; under 500 lines the gaps are small. For one "
        "pair alone, the GPU does not pay: git on one core takes 0.15 milliseconds, the GPU 0.40. For long files that are "
        "largely rewritten, over 4,000 lines and from 20 percent changed, bit-parallel on the CPU is up to 3.3 times "
        "faster. Without a GPU, bit-parallel on the CPU is the choice, up to 69 times faster than git; git only keeps long "
        "files with about 1 percent changed, where its work, proportional to the changes, is the smallest."),
}
slides(TEXT)


def tail():
    """Large files, 77 % changed: the longest pairs alone, then the others (job 950849; all: grid/large-t80)."""
    groups = [('Longest pair', 'zoom/t80-top1'), ('5 longest', 'zoom/t80-top5'), ('20 longest', 'zoom/t80-top20'),
              ('445 others', 'zoom/t80-rest20'), ('All 465', 'grid/large-t80')]
    x0, y0, h, top = 230, 830, 460, 400.0   # axis 0..top ms, linear
    gw, bw = 182, 60
    o = []
    for v in range(0, 401, 100):
        y = y0 - v / top * h
        o.append(f'<line x1="{x0}" y1="{y:.0f}" x2="{x0 + 5 * gw}" y2="{y:.0f}" stroke="{"#5f6473" if v == 0 else "#e3e6f0"}" stroke-width="2"/>')
        o.append(f'<text x="{x0 - 12}" y="{y + 8:.0f}" text-anchor="end" font-size="24" fill="#5f6473">{v} ms</text>')
    for i, (lab, n) in enumerate(groups):
        gx = x0 + i * gw + (gw - 2 * bw - 8) / 2
        for j, k in enumerate(('bpcpu', 'gpudiff')):
            v = T[n][k]
            fill, _ = STYLE[k]
            bx, bh = gx + j * (bw + 8), v / top * h
            o.append(f'<rect x="{bx:.0f}" y="{y0 - bh:.0f}" width="{bw}" height="{bh:.0f}" fill="{fill}" stroke="#6d28d9" stroke-width="2"/>')
            o.append(f'<text x="{bx + bw / 2:.0f}" y="{y0 - bh - 10:.0f}" text-anchor="middle" font-size="22" font-weight="600" fill="#000">{v:.0f}</text>')
        o.append(f'<text x="{x0 + i * gw + gw / 2:.0f}" y="{y0 + 36}" text-anchor="middle" font-size="22" font-weight="700" fill="#000">{lab}</text>')
        o.append(f'<text x="{x0 + i * gw + gw / 2:.0f}" y="{y0 + 64}" text-anchor="middle" font-size="20" fill="#5f6473">{S[n]["median"]:,.0f} lines</text>')
    for j, k in enumerate(('bpcpu', 'gpudiff')):
        fill, _ = STYLE[k]
        lx = x0 + j * 330
        o.append(f'<rect x="{lx}" y="{286}" width="28" height="28" fill="{fill}" stroke="#6d28d9" stroke-width="2"/>')
        o.append(f'<text x="{lx + 40}" y="{309}" font-size="24" font-weight="600" fill="#000">{NAME[k]}</text>')
    top20, rest, alln, one, five = (T[n] for n in ('zoom/t80-top20', 'zoom/t80-rest20', 'grid/large-t80', 'zoom/t80-top1', 'zoom/t80-top5'))
    sc, sg = top20['bpcpu'] / alln['bpcpu'], top20['gpudiff'] / alln['gpudiff']
    lines = S['zoom/t80-top20']['median']
    card = f'''<div class="gpanel arrive2" style="left:1190px; top:300px; width:602px;">
<div class="card tight">
<p class="card-title">Twenty files decide</p>
<p class="sentence">The 20 longest pairs, 4 % of the pairs, alone take {sc:.0%} of the CPU time and {sg:.0%} of the GPU time of all 465.</p>
<p class="card-title">Without them, a tie</p>
<p class="sentence">The 445 others: {rest['gpudiff']:.0f} ms on the GPU, {rest['bpcpu']:.0f} ms on the CPU.</p>
<p class="card-title">One pair, one warp</p>
<p class="sentence">The longest pair alone: {one['gpudiff']:.0f} ms on one warp, {one['bpcpu']:.0f} ms on one CPU core. The 5 longest: {five['gpudiff'] / one['gpudiff']:.1f}× as long as one on the GPU, {five['bpcpu'] / one['bpcpu']:.1f}× on the CPU.</p>
</div>
</div>
'''.replace('%', ' %')
    open(f'{proj}/slides/tail.html', 'w').write(f'''<section id="tail" class="content">
<p class="chapter">4 – ANALYSIS</p>
<p class="title">What slows down the large files?</p>
<p class="ginfo" style="left:128px; top:214px; width:1664px;">Large files, 77 % changed, 465 pairs: the longest pairs measured alone, then all the others.</p>
<svg class="garrows arrive" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="Time of the longest pairs and of the others, bit-parallel on the CPU and on the GPU.">
{chr(10).join(o)}
</svg>
{card}<div class="pageno"></div>
<aside>Why does the GPU lose on large files with many changes? We took the large files at 77 percent changed and timed the longest pairs alone. The 20 longest pairs, about 27,000 lines each and only 4 percent of the pairs, alone take {sc * 100:.0f} percent of the CPU time and {sg * 100:.0f} percent of the GPU time of all 465. Without them, the GPU and the CPU are level, {rest['gpudiff']:.0f} and {rest['bpcpu']:.0f} milliseconds. The reason: one pair is one warp. The longest pair alone takes {one['gpudiff']:.0f} milliseconds on one warp and {one['bpcpu']:.0f} on one CPU core, and the five longest take {five['gpudiff'] / one['gpudiff']:.1f} times as long as one on the GPU, {five['bpcpu'] / one['bpcpu']:.1f} times on the CPU: they hardly overlap. So the limit is not the length on average: it is a few very long files with many changes, and a fix would split one pair over several warps.</aside>
</section>
'''.replace('%} of', '%} of'))


if 'zoom/t80-top1' in T:
    tail()
