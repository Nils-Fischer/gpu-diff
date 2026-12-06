"""Curve slides (changes, sizes) from the times and stats of the grid jobs.
Usage: python3 build_curves.py PROJECT_DIR RESULT_DIR...

changes: time of each tool against the share of changed lines, for small
         files (grid/s465-small-tPP: 465 of them, as many as the large ones) and large files (grid/large-tPP);
sizes:   time of each tool against the file length (grid/size-tPP-B, the
         same 155 pairs per length), with few changes (t01) and many (t80).
Both axes are logarithmic; one y scale per slide, shared by its two panels."""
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
            S[f[0]] = {'pairs': int(f[1]), 'median': float(f[2]), 'lines': int(f[4]), 'pct': float(f[5])}

TOOLS = [('xdiff', 'Myers CPU (git)', '#5f6473', True), ('gpudiff-myers', 'Myers GPU', '#5f6473', False),
         ('bpcpu', 'Bit-parallel CPU', '#6d28d9', True), ('gpudiff', 'Bit-parallel GPU', '#6d28d9', False)]
CHAP = '3 – EVALUATION'


def lg(v):
    return math.log10(v)


def ytick(v):
    return f"{v:g} ms" if v < 1000 else f"{v / 1000:g} s"


def panel(x0, y0, w, h, title, series, xdom, xticks, xfmt, ylo, yhi, xlabel):
    """One panel as SVG: series = {tool: [(x, y), ...]}."""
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
    for t in xticks:
        o.append(f'<line x1="{X(t):.1f}" y1="{y0 + h}" x2="{X(t):.1f}" y2="{y0 + h + 10}" stroke="#5f6473" stroke-width="2"/>')
        o.append(f'<text x="{X(t):.1f}" y="{y0 + h + 40}" text-anchor="middle" font-size="24" fill="#5f6473">{xfmt(t)}</text>')
    o.append(f'<text x="{x0 + w / 2}" y="{y0 + h + 80}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">{xlabel}</text>')
    for key, name, col, cpu in TOOLS:
        pts = series[key]
        path = ' '.join(f'{X(x):.1f},{Y(y):.1f}' for x, y in pts)
        dash = ' stroke-dasharray="12 8"' if cpu else ''
        o.append(f'<polyline points="{path}" fill="none" stroke="{col}" stroke-width="4"{dash}/>')
        for x, y in pts:
            fill = '#ffffff' if cpu else col
            o.append(f'<circle cx="{X(x):.1f}" cy="{Y(y):.1f}" r="8" fill="{fill}" stroke="{col}" stroke-width="4"/>')
    return '\n'.join(o)


def legend_svg(x, y):
    o = []
    for i, (key, name, col, cpu) in enumerate(TOOLS):
        xx = x + i * 380
        dash = ' stroke-dasharray="12 8"' if cpu else ''
        o.append(f'<line x1="{xx}" y1="{y}" x2="{xx + 60}" y2="{y}" stroke="{col}" stroke-width="4"{dash}/>')
        o.append(f'<circle cx="{xx + 30}" cy="{y}" r="8" fill="{"#ffffff" if cpu else col}" stroke="{col}" stroke-width="4"/>')
        o.append(f'<text x="{xx + 76}" y="{y + 9}" font-size="26" font-weight="600" fill="#000">{name}</text>')
    return '\n'.join(o)


def yrange(*groups):
    vals = [y for g in groups for s in g.values() for _, y in s]
    return 10 ** math.floor(lg(min(vals))), 10 ** math.ceil(lg(max(vals)))


def series(names, xkey):
    return {key: [(S[n][xkey], T[n][key]) for n in names] for key, _, _, _ in TOOLS}


def slide(sid, title, lead, left, right, xdom, xticks, xfmt, xlabel, notes):
    ylo, yhi = yrange(left[1], right[1])
    W, H, Y0 = 640, 400, 400
    svg = '\n'.join([legend_svg(250, 300),
                     panel(250, Y0, W, H, left[0], left[1], xdom, xticks, xfmt, ylo, yhi, xlabel),
                     panel(1080, Y0, W, H, right[0], right[1], xdom, xticks, xfmt, ylo, yhi, xlabel)])
    open(f'{proj}/slides/{sid}.html', 'w').write(f'''<section id="{sid}" class="content">
<p class="chapter">{CHAP}</p>
<p class="title">{title}</p>
<p class="ginfo" style="left:128px; top:214px; width:1664px;">{lead}</p>
<svg class="garrows arrive" viewBox="0 0 1920 1080" width="1920" height="1080" aria-label="{title} Time of the four tools, two panels, log scales.">
{svg}
</svg>
<div class="pageno"></div>
<aside>{notes}</aside>
</section>
''')


PCT = ['01', '02', '05', '10', '20', '35', '50', '65', '80']
small = [f'grid/s465-small-t{p}' for p in PCT]   # as many pairs as large
small_all = [f'grid/small-t{p}' for p in PCT]
large = [f'grid/large-t{p}' for p in PCT]


def pf(t):
    return f"{t:g} %"


def note_line(names, xkey, unit):
    return '; '.join(f"at {S[n][xkey]:.3g}{unit}: git {T[n]['xdiff']:.3g}, Myers GPU {T[n]['gpudiff-myers']:.3g}, "
                     f"bit-parallel CPU {T[n]['bpcpu']:.3g}, bit-parallel GPU {T[n]['gpudiff']:.3g} ms" for n in names)


slide('changes', 'What happens as the changes grow?',
      "Old files from git, rewritten with git’s own edits: only the share of changed lines differs.",
      (f"Small files (≤ 2,000 lines, {S[small[0]]['pairs']:,} pairs)", series(small, 'pct')),
      (f"Large files (> 2,000 lines, {S[large[0]]['pairs']:,} pairs)", series(large, 'pct')),
      (0.7, 100), [1, 2, 5, 10, 20, 50, 100], pf, 'Lines changed (log scale)',
      # spoken notes: numbers read from jobs 950663 and 950666 (best of 5 rounds)
      "Now we change one thing at a time. The same old files of git, rewritten with git's own edits, from 1 to 77 percent "
      "of the lines changed, 465 pairs on each side. Time on a log scale, lower is better. Small files: bit-parallel on the "
      "GPU is the fastest everywhere, 1.8 to 3.6 times faster than on the CPU, and Myers on the GPU beats git everywhere, "
      "1.7 to 6.7 times. Large files: Myers on the GPU is slower than git with 1 or 2 percent changed, and faster from 5 "
      "percent on: it needs many changes to keep its threads busy. Bit-parallel on the GPU beats the CPU up to 10 percent "
      "changed, 1.8 to 4.6 times, is level around 20 to 35 percent, and loses beyond, 0.3 to 0.4 times: the diff leaves the "
      "window, the pairs run again with a wider one, and the last ones run almost alone on the GPU. Bit-parallel on the CPU "
      "hardly grows: its work depends on the lines, not on the changes.")

BINS = ['0250', '0500', '1000', '2000', '4000', 'max']
few = [f'grid/bins/size-t01-{b}' for b in BINS]   # jobs 950846 and 950956 (smallest bin again, warm)
many = [f'grid/bins/size-t80-{b}' for b in BINS]


def lf(t):
    return f"{t:,}"


slide('sizes', 'What happens as the files grow?',
      f"{S[few[0]]['pairs']} pairs per point, all of one length: only the length of the files differs.",
      (f"Few changes (about {sum(S[n]['pct'] for n in few) / len(few):.0f} %)", series(few, 'median')),
      (f"Many changes (about {sum(S[n]['pct'] for n in many) / len(many):.0f} %)", series(many, 'median')),
      (70, 10000), [100, 300, 1000, 3000, 10000], lf, 'Median lines per file (log scale)',
      # spoken notes: numbers read from jobs 950846 and 950956 (best of the rounds)
      "Now the other axis: 155 pairs per point, and only the length of the files grows, from about 100 to about 5,000 lines. "
      "With few changes, the gain of bit-parallel on the GPU grows with the length: 1.3 times on files of 100 lines, where "
      "the GPU never goes under about 0.4 milliseconds, 3.7 times at 5,000 lines. Myers on the GPU does the opposite: 2.2 "
      "times faster than git on short files, 2.6 times slower on long ones, because few changes leave most of its threads "
      "waiting. With many changes, bit-parallel on the GPU stays 1.4 to 2.1 times faster than on the CPU up to 4,000 lines, "
      "and only loses on the longest files, over 4,000 lines and up to 35,000. Myers on the GPU stays 2 to 5 times faster "
      "than git.")
for n in small_all + small + large + few + many:
    print(n, S[n]['pairs'], S[n]['median'], S[n]['pct'], *(T[n][k] for k, _, _, _ in TOOLS))
