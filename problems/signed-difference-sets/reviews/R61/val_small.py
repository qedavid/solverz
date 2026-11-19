# Validation: qimg.search (count_all, with and without translation symmetry) vs brute_img.images on small groups.
import math, sys, time
from qimg import search, fp_list, lemma_list, selfconj, factor
from brute_img import images
groups = [[2],[3],[4],[2,2],[5],[6],[7],[8],[2,4],[2,2,2],[9],[3,3]]
cases = 0; bad = 0; nonzero = 0
for mods in groups:
    q = math.prod(mods)
    for w in (1, 2, 3):
        if (w == 3 and q > 6) or (w == 2 and q > 9): continue
        for n in range(1, 14):
            for lam in range(-3, 8):
                s2 = n + lam * w * q
                if s2 < 0: continue
                s = math.isqrt(s2)
                if s * s != s2: continue
                k = n + lam
                if k <= 0 or k > w * q or (k + s) % 2: continue
                ptot = (k + s) // 2
                if n + lam * w > (2*w+1)**2 * q: continue
                b = len(images(mods, w, n, lam * w, s, ptot))
                r1 = search(mods, w, n, lam * w, s, ptot, count_all=True, log=lambda *x: None)
                r2 = search(mods, w, n, lam * w, s, ptot, count_all=True, sym=False, log=lambda *x: None)
                cases += 1; nonzero += b > 0
                print('case', mods, w, n, lam, 'brute', b, 'sym', r1['sols'], 'nosym', r2['sols'], flush=True)
                # without symmetry, every translate is counted: compare orbit count via r1, and r2 >= r1
                if r1['sols'] != b or (r2['sols'] == 0) != (b == 0):
                    bad += 1; print('DIFF', mods, w, n, lam, s, ptot, 'brute', b, 'sym', r1['sols'], 'nosym', r2['sols'])
print('cases', cases, 'with images', nonzero, 'bad', bad)
# lists: lemma vs exact FP where the lemma applies
lb = 0; lc = 0
for d in range(2, 31):
    for n in (1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121):
        if all(selfconj(p, d) for p in factor(n)) and __import__('qimg').phi(d) <= 8:
            A = sorted(fp_list(d, n)); B = sorted(lemma_list(d, n)); lc += 1
            if A != B: lb += 1; print('LIST DIFF', d, n, len(A), len(B))
print('list cases', lc, 'bad', lb)
