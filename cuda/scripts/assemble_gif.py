"""assemble_gif.py DIR SID: frames-SID/f*.png + SID.timing -> SID.gif (loops forever; the last frame blends back into the first)."""
import glob
import sys
from PIL import Image

d, sid = sys.argv[1], sys.argv[2]
lines = open(f'{d}/{sid}.timing').read().split('\n')
ms = [int(x) for x in lines if x.isdigit()]
nb = int([x for x in lines if x.startswith('blend')][0].split()[1])
frames = [Image.open(p).convert('RGB') for p in sorted(glob.glob(f'{d}/frames-{sid}/f*.png'))]
assert len(frames) == len(ms), (len(frames), len(ms))
for k in range(1, nb):   # back to the start: a short cross-fade
    frames.append(Image.blend(frames[len(ms) - 1], frames[0], k / nb))
    ms.append(45)
pal = frames[len(ms) // 2].quantize(colors=255, method=Image.Quantize.MEDIANCUT)
p = pal.getpalette()
for i in range(0, len(p), 3):   # the page is pure white: no off-white box around the GIF
    if min(p[i:i + 3]) >= 240:
        p[i:i + 3] = [255, 255, 255]
pal.putpalette(p)
q = [f.quantize(palette=pal, dither=Image.Dither.NONE) for f in frames]
q[0].save(f'{d}/{sid}.gif', save_all=True, append_images=q[1:], duration=ms, loop=0, optimize=True, disposal=1)
print(sid, len(q), 'frames', sum(ms) / 1000, 's')
