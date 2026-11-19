# Interval checks must not change any answer: brute force vs qimg(iv=4) counts on small groups; and planted known sets.
import math
from qimg import search
from brute_img import images
bad = tot = 0
for mods in ([2,2],[4],[2,4],[2,2,2],[8],[3,3],[9],[6],[2,6]):
    q = math.prod(mods)
    for w in (1, 2):
        for n in range(1, 14):
            for lam in range(-3, 8):
                s2 = n + lam * w * q
                if s2 < 0 or math.isqrt(s2) ** 2 != s2: continue
                s = math.isqrt(s2); k = n + lam
                if k <= 0 or k > w * q or (k + s) % 2 or (w == 2 and q > 8): continue
                b = len(images(mods, w, n, lam * w, s, (k + s) // 2))
                r = search(mods, w, n, lam * w, s, (k + s) // 2, count_all=True, iv=4, log=lambda *a: None)
                tot += 1; bad += r['sols'] != b
                if r['sols'] != b: print('DIFF', mods, w, n, lam, b, r['sols'], flush=True)
print('cases', tot, 'bad', bad, flush=True)
