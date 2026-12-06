"""Chart slides (idea1, idea1read, idea2, best, compare) from one times.tsv.
Usage: python3 build_slides.py TIMES_TSV PROJECT_DIR

All charts share one log scale (1 ms to 10 s) and one bar group per tool, with
the same id on every slide, so the magic transition moves a group from one
slide to the next."""
import math
import sys

tsv, proj = sys.argv[1], sys.argv[2]
G, R, O = '#15803d', '#b91c1c', '#b45309'
D = [('sf', 'small-few', 's1'), ('sm', 'small-many', 's2'), ('lf', 'large-few', 's3'), ('lm', 'large-many', 's4')]
t = {}
for line in open(tsv).read().split('\n')[1:]:
    if line:
        f = line.split('\t')
        t.setdefault(f[0].split('/')[-1], {})[f[1]] = min(float(x) for x in f[4].split())   # best of the rounds
T = {'mc': [t[n]['xdiff'] for _, n, _ in D],
     'mg': [t[n]['gpudiff-myers'] for _, n, _ in D],
     'bc': [t[n]['bpcpu'] for _, n, _ in D],
     'bg': [t[n]['gpudiff'] for _, n, _ in D]}
NAME = {'mc': 'Myers CPU (git)', 'mg': 'Myers GPU', 'bc': 'Bit-parallel CPU', 'bg': 'Bit-parallel GPU'}
CHAP = '3 – EVALUATION'


def lab(v):
    return f"{v:.2f}" if v < 10 else (f"{v:.1f}" if v < 100 else f"{v:.0f}")


def fx(v):
    return f"{v:.1f}×" if v < 10 else f"{v:.0f}×"


def colr(v):
    return G if v >= 1.15 else (R if v < 0.87 else O)


def word(v):
    return "faster" if v >= 1.15 else ("slower" if v < 0.87 else "the same")


def span(x, c):
    return f'<b><span style="color:{c}">{x}</span></b>'


# one scale for every chart: decades from LO to HI, PPD pixels per decade
allv = sum(T.values(), [])
LO = 10 ** math.floor(math.log10(min(allv)))
HI = 10 ** math.ceil(math.log10(max(allv)))
DEC = round(math.log10(HI / LO))
PPD = 420 / DEC
TOP, BASE = 60, 480          # grid top and baseline inside the chart
GW, BW = 274, 70             # group width, bar pitch (64 px column + 6 px gap)


def hgt(v):
    return max(2, round(PPD * math.log10(v / LO)))


def tick(v):
    return f"{v:g} ms" if v < 1000 else f"{v / 1000:g} s"


def grid(width):
    o = []
    for i in range(DEC + 1):
        y = TOP + round(PPD * i)
        extra = ' background:#5f6473;' if i == DEC else ''
        o.append(f'<div class="gline" style="left:110px; top:{y}px; width:{width}px;{extra}"></div>')
        o.append(f'<p class="tick" style="left:0px; top:{y - 12}px;">{tick(LO * 10 ** (DEC - i))}</p>')
    return '\n'.join(o)


def group(k, x, frag=None):
    f = f' fragment" data-fragment-index="{frag}' if frag else ''
    bars = '\n'.join(f'<div class="barcol"><p class="bval">{lab(v)}</p><div class="bar {s}" style="height:{hgt(v)}px;"></div></div>'
                     for (_, _, s), v in zip(D, T[k]))
    return (f'<div id="g-{k}" class="groups{f}" style="left:{x}px; top:{TOP}px; height:{BASE - TOP}px;">\n'
            f'<div class="bars">\n{bars}\n</div>\n</div>\n'
            f'<p id="x-{k}" class="xlab{f}" style="left:{x + GW // 2 - 150}px; top:{BASE + 16}px; width:300px;">{NAME[k]}</p>')


def legend(xs):
    o = []
    for (k, n, s), x in zip(D, xs):
        o.append(f'<div id="sw-{k}" class="dsw {s}" style="left:{x}px; top:276px;"></div>')
        o.append(f'<p id="n-{k}" class="lname" style="left:{x + 40}px; top:274px; width:220px;">{n}</p>')
    return '\n'.join(o)


def chart(style, width, body):
    return (f'<div id="m-chart" class="mchart" style="{style} width:{width}px;">\n'
            f'<p class="axt" style="left:0px; top:-30px; width:400px;">Time of the whole diff</p>\n'
            f'{grid(width - 110)}\n{body}\n</div>')


def points(vals, idx):
    return '\n'.join(f'<p class="sentence fragment" data-fragment-index="{idx}"><b>{n}:</b> {span(fx(v), colr(v))} {word(v)}</p>'
                     for (k, n, s), v in zip(D, vals))


def notes(vals):
    return ', '.join(f"{fx(v)} on {n}" for (k, n, s), v in zip(D, vals))


def write(sid, html):
    open(f'{proj}/slides/{sid}.html', 'w').write(html)


X1, X2 = 170, 644            # the two groups of a two-tool chart
LEFT = "left:128px; bottom:128px;"



def pts(vals):
    return '\n'.join(f'<p class="sentence"><b>{n}:</b> {span(fx(v), colr(v))} {word(v)}</p>'
                     for (k, n, s), v in zip(D, vals))


# idea1 is no longer shown: the deck goes from the data straight to idea1read
write('idea1', f'''<section id="idea1" class="content" hidden>
<p class="chapter">{CHAP}</p>
<p class="title">Is Myers faster on the GPU?</p>
{legend([380, 700, 1020, 1340])}
{chart("bottom:128px; left:460px;", 1000, group('mc', X1) + chr(10) + group('mg', X2))}
<div class="pageno"></div>
<aside>Not shown: the chart now arrives directly on the next slide.</aside>
</section>
''')


def twochart(sid, title, a, b, vals, against, note):
    return f'''<section id="{sid}" class="content" data-transition="fade">
<p class="chapter">{CHAP}</p>
<p class="title">{title}</p>
{legend([168, 408, 648, 888])}
{chart(LEFT, 1000, group(a, X1) + chr(10) + group(b, X2)).replace('class="mchart"', 'class="mchart arrive"', 1)}
<div class="gpanel arrive2" style="left:1180px; width:612px; top:270px;">
<div class="card tight">
<p class="card-title">What do we see? ({against})</p>
{pts(vals)}
</div>
</div>
<div class="pageno"></div>
<aside>{note}</aside>
</section>
'''


sp = [g / m for g, m in zip(T['mc'], T['mg'])]
write('idea1read', twochart('idea1read', 'Is Myers faster on the GPU?', 'mc', 'mg', sp, 'against git',
      f"Here is our first idea measured. The vertical axis is the time of the whole diff of one input, on a log scale: lower is better. "
      f"On the left, git's own Myers on the CPU with all its threads; on the right, the same algorithm on the GPU. Blue: small files, orange: large files; light: few changes, dark: many. "
      f"Against git: {notes(sp)}. Myers' work is the number of changes: with many changes each round has many diagonals and the 32 threads are busy. "
      f"On large files with few changes git is already fast, and each round has only a few diagonals, so most threads wait: the GPU is slower than git."))
sp2 = [c / g for c, g in zip(T['bc'], T['bg'])]
write('idea2', twochart('idea2', 'Is bit-parallel faster on the GPU?', 'bc', 'bg', sp2, 'against CPU',
      f"Now the same chart for bit-parallel: our CPU version on the left, our GPU version on the right. Against the CPU version: {notes(sp2)}. "
      f"Here the work does not depend on the number of changes but on the number of lines: large files fill the 32 threads, so large files with few changes gain the most. "
      f"With many changes the diff leaves the window of 32 words, so those pairs run again with a wider window; the last large pairs run almost alone on the GPU, one warp each, and the GPU loses."))

# best: the four tools side by side
XB = {'mc': 170, 'mg': 530, 'bc': 890, 'bg': 1250}
W4 = 1560
body = '\n'.join([f'<div style="position:absolute; left:{(XB["mg"] + GW + XB["bc"]) // 2}px; top:20px; width:2px; height:{BASE - 20}px; background:#d2d4e8;"></div>']
                 + [group(k, XB[k]) for k in XB])
best = [min(T, key=lambda k: T[k][i]) for i in range(4)]
fast = {'mc': 'Myers on the CPU', 'mg': 'Myers on the GPU', 'bc': 'bit-parallel on the CPU', 'bg': 'bit-parallel on the GPU'}
write('best', f'''<section id="best" class="content">
<p class="chapter">{CHAP}</p>
<p class="title">Which is the fastest overall?</p>
{legend([300, 540, 780, 1020])}
{chart("left:180px; bottom:128px;", W4, body).replace('class="mchart"', 'class="mchart arrive"', 1)}
<div class="pageno"></div>
<aside>All four versions together, on the same scale. The fastest: {', '.join(f"{fast[k]} on {n}" for k, (_, n, _) in zip(best, D))}. So bit-parallel wins on every input, and its GPU version on every input except large files with many changes.</aside>
</section>
''')

# compare: the 2 x 2 of the four tools, times in the boxes, factors on the arrows
CW, CH = 380, 150
CX, GX = 420, 1120           # the cross is centred on x = 960
Y1, Y2 = 370, 670
SW = '<div style="width:95px; display:flex; justify-content:center;"><div class="{}" style="width:24px; height:24px;"></div></div>'
CNAME = {'mc': 'git diff', 'mg': 'Myers GPU', 'bc': 'Bit-parallel CPU', 'bg': 'Bit-parallel GPU'}


def cell(k, x, y):
    sw = ''.join(SW.format(s) for _, _, s in D)
    nums = ''.join(f'<p class="mnum" style="width:95px; font-size:28px;">{lab(v)}</p>' for v in T[k])
    return (f'<div class="mcell" style="left:{x}px; top:{y}px; width:{CW}px; height:{CH}px; gap:8px;">\n'
            f'<p class="mname" style="font-family:Inter, sans-serif; font-size:26px;">{CNAME[k]}</p>\n'
            f'<div class="mrow">{sw}</div>\n<div class="mrow">{nums}</div>\n</div>')


def facs(f, size=26):
    return ' · '.join(f'<span style="color:{colr(v)}">{fx(v)}</span>' for v in f)


MK = '<marker id="cmp-ah-{0}" markerUnits="userSpaceOnUse" markerWidth="22" markerHeight="22" refX="20" refY="11" orient="auto"><path d="M0,0 L22,11 L0,22 z" fill="#054b79"/></marker>'
gm = [T['mc'][i] / T['mg'][i] for i in range(4)]
gb = [T['bc'][i] / T['bg'][i] for i in range(4)]
am = [T['mc'][i] / T['bc'][i] for i in range(4)]
ag = [T['mg'][i] / T['bg'][i] for i in range(4)]
x0, x1 = CX + CW + 14, GX - 14
hz = []
for y, f in ((Y1 + CH // 2, gm), (Y2 + CH // 2, gb)):
    hz.append(f'<line x1="{x0}" y1="{y}" x2="{x1}" y2="{y}" stroke="#054b79" stroke-width="4" marker-end="url(#cmp-ah-h)"/>')
hzt = []
for y, f in ((Y1 + CH // 2, gm), (Y2 + CH // 2, gb)):
    hzt.append(f'<p class="mfac" style="left:{CX + CW}px; top:{y - 42}px; width:{GX - CX - CW}px; text-align:center;"><b>GPU</b></p>')
    hzt.append(f'<p class="mfac" style="left:{CX + CW}px; top:{y + 14}px; width:{GX - CX - CW}px; text-align:center; font-size:24px;">{facs(f)}</p>')
vt = []
vl = []
for cx, f, side in ((CX + CW // 2, am, 'l'), (GX + CW // 2, ag, 'r')):
    vl.append(f'<line x1="{cx}" y1="{Y1 + CH + 12}" x2="{cx}" y2="{Y2 - 12}" stroke="#054b79" stroke-width="4" marker-end="url(#cmp-ah-v)"/>')
    if side == 'l':
        pos, al = f'left:{cx - 26 - 330}px;', 'right'
    else:
        pos, al = f'left:{cx + 26}px;', 'left'
    vt.append(f'<p class="mfac" style="{pos} top:{Y1 + CH + 30}px; width:330px; text-align:{al};"><b>Algorithm</b></p>')
    vt.append(f'<p class="mfac" style="{pos} top:{Y1 + CH + 64}px; width:330px; text-align:{al};">{facs(f)}</p>')
leg = '\n'.join(f'<div class="dsw {s}" style="left:{x}px; top:292px;"></div>\n<p class="lname" style="left:{x + 40}px; top:290px; width:220px;">{n}</p>'
                for (k, n, s), x in zip(D, [485, 735, 985, 1235]))
write('compare', f'''<section id="compare" class="content">
<p class="chapter">{CHAP}</p>
<p class="title">Where does the speedup come from?</p>
{leg}
{cell('mc', CX, Y1)}
{cell('mg', GX, Y1)}
{cell('bc', CX, Y2)}
{cell('bg', GX, Y2)}
<p class="ginfo" style="left:{CX}px; top:{Y2 + CH + 16}px; width:{GX + CW - CX}px; text-align:center;">Time in ms. On an arrow: time before / time after.</p>
<div class="fragment" data-fragment-index="1" style="position:absolute; left:0; top:0; width:1920px; height:1080px;">
<svg class="garrows" viewBox="0 0 1920 1080" aria-label="Arrows from the CPU boxes to the GPU boxes: the GPU">
<defs>{MK.format('h')}</defs>
{chr(10).join(hz)}
</svg>
{chr(10).join(hzt)}
</div>
<div class="fragment" data-fragment-index="2" style="position:absolute; left:0; top:0; width:1920px; height:1080px;">
<svg class="garrows" viewBox="0 0 1920 1080" aria-label="Arrows from Myers down to bit-parallel: the algorithm">
<defs>{MK.format('v')}</defs>
{chr(10).join(vl)}
</svg>
{chr(10).join(vt)}
</div>
<div class="pageno"></div>
<aside>The four versions with their times. Going right changes only the hardware, CPU to GPU: for Myers {notes(gm)}; for bit-parallel {notes(gb)}. Going down changes only the algorithm, Myers to bit-parallel: on the CPU {notes(am)}; on the GPU {notes(ag)}. Following the arrows from git to bit-parallel on the GPU, the biggest factors come from the algorithm; the GPU adds up to {fx(max(gb))}, except on large files with many changes where it loses.</aside>
</section>
''')
print('gpu myers', [fx(v) for v in gm], 'gpu bp', [fx(v) for v in gb])
print('algo cpu', [fx(v) for v in am], 'algo gpu', [fx(v) for v in ag])
print('best', best)
