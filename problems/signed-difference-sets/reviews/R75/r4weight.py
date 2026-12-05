# R4's fibre-weight congruence needs |D| (hence the fibre weights w on H = G/dG) to be t-invariant.
# That holds for t in the image of M_G; brauerq.py takes t from M_H = cap <p> mod d. Scan stored objects
# for d with M_H != image(M_G), and test whether Y and w are invariant under M_H.
import sys, os, glob, math, re, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grp import *
from objcheck import parse
cnt = collections.Counter()
for fn in glob.glob('objects/O*.txt'):
    grp, v, k, lam, D = parse(fn); n = k - lam
    if n <= 1 or math.gcd(v, n) != 1: continue
    e = lcm_list(grp); s = sum(D.values())
    W = [sum(sg * x[i] for x, sg in D.items()) % grp[i] for i in range(len(grp))]
    si = pow(s % e, -1, e); a = tuple(w * si % m for w, m in zip(W, grp))
    E = {tuple((xi - ai) % m for xi, ai, m in zip(x, a, grp)): sg for x, sg in D.items()}
    MG = multiplier_group(n, e)
    for d in range(2, e + 1):
        if e % d: continue
        hg = [math.gcd(d, m) for m in grp]
        MH = multiplier_group(n, d); img = sorted({t % d for t in MG})
        if MH == img: cnt['same'] += 1; continue
        Y = collections.Counter(); w = collections.Counter()
        for x, sg in E.items():
            h = tuple(xi % mi for xi, mi in zip(x, hg)); Y[h] += sg; w[h] += 1
        Yinv = all(Y[act(t, h, hg)] == Y[h] for t in MH for h in elements(hg))
        winv = all(w[act(t, h, hg)] == w[h] for t in MH for h in elements(hg))
        cnt[('differ', 'Y inv' if Yinv else 'Y NOT inv', 'w inv' if winv else 'w NOT inv')] += 1
        print(os.path.basename(fn), grp, (v, k, lam), 'n', n, 'd', d, '|img|', len(img), '|M_H|', len(MH), Yinv, winv)
print(cnt)
