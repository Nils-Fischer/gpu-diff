"""Looping GIFs of the two curve slides (no click): the curves glide from one step to the next.
Usage: python3 build_gif.py OUT_DIR RESULT_DIR...
Writes OUT_DIR/frames-<sid>/fNNN.html (one HTML page per frame, screenshotted by render_frames.sh)
and OUT_DIR/<sid>.timing (frame durations in ms)."""
import math
import os
import sys

out, dirs = sys.argv[1], sys.argv[2:]
sys.argv = ['build_ladder.py', '/nonexistent'] + dirs
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import build_ladder as B  # noqa: E402  (reads the times; writes nothing on import)

W, H, OX, OY = 1664, 680, 128, 270      # the GIF is this window of the slide
PX, PY, PW, PH = 330, 400, 1000, 450
YLO, YHI = 0.1, 100000
MORPH, NB = 45, 8   # ms per glide frame; frames of the cross-fade back to the start


def ease(f):
    return f * f * (3 - 2 * f)


def frame(steps, a, b, f, step_title, xdom, xticks, xfmt, xlabel):
    def X(v):
        return PX + (B.lg(v) - B.lg(xdom[0])) / (B.lg(xdom[1]) - B.lg(xdom[0])) * PW

    def Y(v):
        return PY + PH - (B.lg(v) - B.lg(YLO)) / (B.lg(YHI) - B.lg(YLO)) * PH

    def mixlog(u, v):
        return math.exp(math.log(u) * (1 - f) + math.log(v) * f)
    o = [B.legend_svg(250, 296),
         f'<text x="{PX + PW / 2}" y="{PY - 24}" text-anchor="middle" font-size="30" font-weight="700" fill="#000">{steps[b if f > 0.5 else a][0]}</text>']
    d = YLO
    while d <= YHI * 1.001:
        o.append(f'<line x1="{PX}" y1="{Y(d):.1f}" x2="{PX + PW}" y2="{Y(d):.1f}" stroke="{"#5f6473" if d == YLO else "#e3e6f0"}" stroke-width="2"/>')
        o.append(f'<text x="{PX - 12}" y="{Y(d) + 8:.1f}" text-anchor="end" font-size="24" fill="#5f6473">{B.ytick(d)}</text>')
        d *= 10
    o.append(f'<text transform="translate({PX - 130} {PY + PH / 2}) rotate(-90)" text-anchor="middle" font-size="24" font-weight="600" fill="#000">Time (log scale)</text>')
    for tk in xticks:
        o.append(f'<line x1="{X(tk):.1f}" y1="{PY + PH}" x2="{X(tk):.1f}" y2="{PY + PH + 10}" stroke="#5f6473" stroke-width="2"/>')
        o.append(f'<text x="{X(tk):.1f}" y="{PY + PH + 40}" text-anchor="middle" font-size="24" fill="#5f6473">{xfmt(tk)}</text>')
    o.append(f'<text x="{PX + PW / 2}" y="{PY + PH + 82}" text-anchor="middle" font-size="24" font-weight="600" fill="#000">{xlabel}</text>')
    for key, col, cpu in B.TOOLS:
        pts = [(mixlog(x0, x1), mixlog(y0, y1)) for (x0, y0), (x1, y1) in zip(steps[a][1][key], steps[b][1][key])]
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
    svg = '\n'.join(o)
    return f'''<!doctype html><html><head><meta charset="utf-8"><link href="https://fonts.googleapis.com/css2?family=Inter:wght@400;600;700&display=swap" rel="stylesheet">
<style>html,body{{margin:0;background:#fff}}svg text{{font-family:Inter}}</style></head><body>
<svg viewBox="{OX} {OY} {W} {H}" width="{W}" height="{H}" xmlns="http://www.w3.org/2000/svg">{svg}</svg></body></html>'''


def make(sid, steps, hold, last, nm, *args):
    """hold / last: ms on each step / on the last one; nm - 1 frames per glide."""
    d = f'{out}/frames-{sid}'
    os.makedirs(d, exist_ok=True)
    seq = []   # (a, b, f, ms)
    for i in range(len(steps)):
        seq.append((i, i, 0.0, last if i == len(steps) - 1 else hold))
        if i + 1 < len(steps):
            seq += [(i, i + 1, ease(k / nm), MORPH) for k in range(1, nm)]
    for n, (a, b, f, ms) in enumerate(seq):
        open(f'{d}/f{n:03d}.html', 'w').write(frame(steps, a, b, f, *args))
    open(f'{out}/{sid}.timing', 'w').write('\n'.join(str(s[3]) for s in seq) + f'\nblend {NB}\n')
    print(sid, len(seq), 'frames')


make('changes', [B.by_pct(L) for L in B.LENS], 420, 1200, 7, 'Lines per file', (0.7, 100), [1, 2, 5, 10, 20, 50, 100], lambda v: f'{v:g} %', 'Lines changed (log scale)')
make('sizes', [B.by_len(p) for p in B.PCTS], 380, 1000, 6, 'Lines changed', (70, 40000), [100, 400, 1600, 6400, 25600], B.lfmt, 'Lines per file (log scale)')
