"""Export the deck as ONE standalone HTML file (eTL): every slide, deck.css, the fonts and the
GIFs inlined, and a small player that replays the deck: clicks (fragments, lowest
data-fragment-index first), magic move between slides with data-transition="magic"
(same id on both slides), a cross-fade otherwise, page numbers, GIFs restarted on arrival.

  python3 export_html.py            -> export/GPU_Diff_slides.html
Keys: right / space / page down / click = next; left / page up / shift+click = back;
Home / End; F = full screen; N = speaker notes.
Test hook: #s=N&f=K opens slide N (1-based) at click K (-1: all clicks), with no animation;
#t=N&f=K&ms=T then does one step forward and freezes every animation at T ms.
"""
import base64, json, os, re

HERE = os.path.dirname(os.path.abspath(__file__))
P = f'{HERE}/deck/project'
deck = json.load(open(f'{P}/deck.json'))
css = open(f'{P}/deck.css').read()
blobs = json.load(open(f'{HERE}/blobs.json'))

# fonts: the deck's Google Fonts, inlined
fcss = open(f'{HERE}/export/fonts/fonts.css').read()
import hashlib
def inline_font(m):
    u = m.group(1)
    f = f"{HERE}/export/fonts/{hashlib.md5((u + chr(10)).encode()).hexdigest()[:12]}.woff2"
    return "url(data:font/woff2;base64," + base64.b64encode(open(f, 'rb').read()).decode() + ")"
fcss = re.sub(r"url\((https://fonts\.gstatic\.com[^)]*)\)", inline_font, fcss)
assert 'gstatic' not in fcss

gif = {}
for sid, b in blobs.items():
    p = f'{HERE}/kgif/{sid}.gif'
    if os.path.exists(p):
        gif[b] = 'data:image/gif;base64,' + base64.b64encode(open(p, 'rb').read()).decode()

secs = []
for sid in deck['order']:
    h = open(f'{P}/slides/{sid}.html').read().strip()
    for b, d in gif.items():
        h = h.replace(f'src="{b}"', f'src="{d}"')
    assert '/_blob/' not in h, sid
    h = h.replace('<section ', '<section class-off ', 1)
    secs.append(h)
body = '\n'.join(secs).replace('<section class-off ', '<section data-off ')

BASE = """
html, body { margin: 0; height: 100%; background: #1d1d1f; overflow: hidden; }
#stage { position: absolute; left: 0; top: 0; width: 1920px; height: 1080px; transform-origin: 0 0; overflow: hidden; background: #ffffff; }
#stage > section { position: absolute; left: 0; top: 0; width: 1920px; height: 1080px; overflow: hidden; }
#stage > section[data-off] { display: none !important; }
p { margin: 0; font-size: 32px; font-weight: 400; }
aside { display: none; }
svg text { font-family: Inter, Arial, sans-serif; }
.pageno::after { content: none !important; }
#notes { position: fixed; left: 0; right: 0; bottom: 0; max-height: 40%; overflow: auto; background: rgba(20,20,24,.94); color: #fff;
  font: 18px/1.45 Inter, Arial, sans-serif; padding: 14px 22px; display: none; z-index: 9; }
"""

JS = r"""
(function () {
  const stage = document.getElementById('stage');
  const slides = Array.from(stage.children).filter(e => e.tagName === 'SECTION');
  const notes = document.getElementById('notes');
  let S = 1, cur = 0, busy = [];
  const D = 700;                      // magic move, ms
  // fragments of each slide, in click order: indexed first (lowest first), then file order
  const G = slides.map(s => {
    const fr = Array.from(s.querySelectorAll('.fragment'));
    const ix = fr.filter(f => f.hasAttribute('data-fragment-index'));
    const keys = Array.from(new Set(ix.map(f => +f.getAttribute('data-fragment-index')))).sort((a, b) => a - b);
    const g = keys.map(k => ix.filter(f => +f.getAttribute('data-fragment-index') === k));
    fr.filter(f => !f.hasAttribute('data-fragment-index')).forEach(f => g.push([f]));
    return g;
  });
  const step = slides.map(() => 0);
  slides.forEach((s, i) => s.querySelectorAll('.pageno').forEach(p => { p.textContent = String(i + 1); }));

  function fit() {
    const W = innerWidth, H = innerHeight;
    S = Math.min(W / 1920, H / 1080);
    stage.style.transform = `translate(${(W - 1920 * S) / 2}px, ${(H - 1080 * S) / 2}px) scale(${S})`;
  }
  function setStep(i, n, instant) {
    G[i].forEach((g, k) => g.forEach(f => {
      if (instant) f.style.transition = 'none';
      f.classList.toggle('visible', k < n);
    }));
    if (instant) { void stage.offsetWidth; G[i].forEach(g => g.forEach(f => { f.style.transition = ''; })); }
    step[i] = n;
  }
  function finish() { busy.forEach(a => { try { a.finish(); } catch (e) {} }); busy = []; stage.querySelectorAll('.ghost').forEach(g => g.remove()); }
  function restartGifs(s) { s.querySelectorAll('img').forEach(im => { const u = im.src; im.src = ''; im.src = u; }); }
  function ghostOf(a) {
    const g = a.cloneNode(true);
    g.classList.add('ghost'); g.removeAttribute('id'); g.removeAttribute('data-off');
    g.querySelectorAll('aside').forEach(x => x.remove());
    g.style.pointerEvents = 'none'; g.style.zIndex = 5;
    return g;
  }
  const anim = (el, kf, opt) => { const a = el.animate(kf, opt); busy.push(a); a.onfinish = () => { busy = busy.filter(x => x !== a); }; return a; };
  const own = s => Array.from(s.querySelectorAll('[id]')).filter(e => !e.closest('svg'));

  function show(j) { slides.forEach((s, i) => { if (i === j) s.removeAttribute('data-off'); else s.setAttribute('data-off', ''); }); }

  function fade(a, b, j) {
    const g = ghostOf(a);
    show(j);
    stage.appendChild(g);
    anim(g, [{ opacity: 1 }, { opacity: 0 }], { duration: 350, easing: 'ease' }).onfinish = () => g.remove();
  }
  function magic(a, b, j) {
    const A = {}; own(a).forEach(e => { A[e.id] = { r: e.getBoundingClientRect(), html: e.className + '|' + e.innerHTML }; });
    const g = ghostOf(a);
    const gm = {}; Array.from(g.querySelectorAll('[id]')).filter(e => !e.closest('svg')).forEach(e => { gm[e.id] = e; });
    g.querySelectorAll('[id]').forEach(e => e.removeAttribute('id'));
    g.style.background = 'transparent';
    show(j);
    const moved = new Set();
    own(b).forEach(e => {
      const o = A[e.id]; if (!o) return;
      const r = e.getBoundingClientRect(); if (!r.width || !r.height || !o.r.width || !o.r.height) return;
      moved.add(e);
      const dx = (o.r.left - r.left) / S, dy = (o.r.top - r.top) / S, sx = o.r.width / r.width, sy = o.r.height / r.height;
      const same = o.html === e.className + '|' + e.innerHTML;
      anim(e, [{ transformOrigin: '0 0', transform: `translate(${dx}px, ${dy}px) scale(${sx}, ${sy})` },
               { transformOrigin: '0 0', transform: 'none' }], { duration: D, easing: 'ease-in-out' });
      const ge = gm[e.id];
      if (same) { if (ge) ge.style.visibility = 'hidden'; }
      else {
        const op = getComputedStyle(e).opacity;
        anim(e, [{ opacity: 0 }, { opacity: op }], { duration: D, easing: 'ease-in', composite: 'replace' });
        if (ge) anim(ge, [{ transformOrigin: '0 0', transform: 'none', opacity: 1 },
                          { transformOrigin: '0 0', transform: `translate(${-dx * (1 / sx)}px, ${-dy * (1 / sy)}px) scale(${1 / sx}, ${1 / sy})`, opacity: 0 }],
                         { duration: D, easing: 'ease-in-out', fill: 'forwards' });
      }
    });
    // what is new on b fades in; what leaves a fades out with the ghost
    Array.from(b.children).forEach(c => {
      if (c.tagName === 'ASIDE' || moved.has(c) || Array.from(moved).some(m => c.contains(m))) return;
      const op = getComputedStyle(c).opacity; if (+op === 0) return;
      anim(c, [{ opacity: 0 }, { opacity: op }], { duration: D, easing: 'ease' });
    });
    stage.appendChild(g);
    Array.from(g.children).forEach(c => {
      if (c.style.visibility === 'hidden') return;
      anim(c, [{ opacity: getComputedStyle(c).opacity }, { opacity: 0 }], { duration: D * 0.6, easing: 'ease', fill: 'forwards' });
    });
    const ga = g.animate([{ opacity: 1 }, { opacity: 1 }], { duration: D + 50 }); busy.push(ga); ga.onfinish = () => g.remove();
  }
  function go(j, n, dir) {
    finish();
    if (j < 0 || j >= slides.length) return;
    const a = slides[cur], b = slides[j];
    setStep(j, n, true);
    if (j === cur) return;
    const how = (dir > 0 ? a : b).getAttribute('data-transition');
    if (how === 'magic' && Math.abs(j - cur) === 1) magic(a, b, j); else fade(a, b, j);
    restartGifs(b);
    cur = j;
    notes.textContent = (b.querySelector('aside') || {}).textContent || '';
    try { history.replaceState(null, '', '#' + (j + 1)); } catch (e) {}
  }
  function next() {
    if (step[cur] < G[cur].length) { finish(); setStep(cur, step[cur] + 1, false); }
    else if (cur + 1 < slides.length) go(cur + 1, 0, 1);
  }
  function prev() {
    if (step[cur] > 0) { finish(); setStep(cur, step[cur] - 1, false); }
    else if (cur > 0) go(cur - 1, G[cur - 1].length, -1);
  }
  addEventListener('keydown', e => {
    const k = e.key;
    if (['ArrowRight', 'ArrowDown', ' ', 'PageDown', 'Enter'].includes(k)) { e.preventDefault(); next(); }
    else if (['ArrowLeft', 'ArrowUp', 'PageUp', 'Backspace'].includes(k)) { e.preventDefault(); prev(); }
    else if (k === 'Home') go(0, 0, -1);
    else if (k === 'End') go(slides.length - 1, G[slides.length - 1].length, 1);
    else if (k === 'f' || k === 'F') { if (!document.fullscreenElement) document.documentElement.requestFullscreen().catch(() => {}); else document.exitFullscreen(); }
    else if (k === 'n' || k === 'N') notes.style.display = notes.style.display === 'block' ? 'none' : 'block';
  });
  addEventListener('click', e => { if (e.shiftKey) prev(); else next(); });
  addEventListener('contextmenu', e => { e.preventDefault(); prev(); });
  addEventListener('resize', fit);
  fit();

  // start: #N, or the test hooks #s=N&f=K / #t=N&f=K&ms=T
  const q = new URLSearchParams(location.hash.slice(1).includes('=') ? location.hash.slice(1) : '');
  const at = (v, i) => (+v < 0 ? G[i].length : +v);
  slides.forEach((s, i) => { if (i) s.setAttribute('data-off', ''); });
  if (q.has('s')) { const i = +q.get('s') - 1; show(i); cur = i; setStep(i, at(q.get('f') || 0, i), true); }
  else if (q.has('t')) {
    const i = +q.get('t') - 1; show(i); cur = i; setStep(i, at(q.get('f') || 0, i), true);
    G.forEach((g, k) => { if (k !== i) setStep(k, k < i ? g.length : 0, true); });
    void stage.offsetWidth;
    (q.get('dir') === '-1' ? prev : next)();
    const T = +(q.get('ms') || 0);
    document.getAnimations().forEach(a => { a.pause(); a.currentTime = T; });
  }
  else { const n = parseInt(location.hash.slice(1), 10); const i = n >= 1 && n <= slides.length ? n - 1 : 0; show(i); cur = i; setStep(i, 0, true); }
  restartGifs(slides[cur]);
  notes.textContent = (slides[cur].querySelector('aside') || {}).textContent || '';
})();
"""

html = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{deck.get('title', 'Slides')}</title>
<style>
{fcss}
{BASE}
{css}
</style>
</head>
<body>
<div id="stage">
{body}
</div>
<div id="notes"></div>
<script>{JS}</script>
</body>
</html>
"""
os.makedirs(f'{HERE}/export', exist_ok=True)
out = f'{HERE}/export/GPU_Diff_slides.html'
open(out, 'w').write(html)
print(out, f'{len(html) / 1e6:.1f} MB', len(secs), 'slides')
