"""Teeth of the known-set control: on how many (set, quotient, proper prime subset P) does M_P contain a t that is NOT a
multiplier of the normalised D_H (so MF's tests had to refuse it)?  And which tests would have wrongly passed?"""
import sys, os, re, glob, math, itertools
import numpy as np
from mfi import Grp, cyc, factor
OBJ = "problems/signed-difference-sets/objects/"
st = dict(cases=0, P=0, refuse=0); ex_rows = []
for fn in glob.glob(OBJ + "O*.txt"):
    L = open(fn).read().split('\n'); m = re.match(r'(\S+)\s+\((\d+),(\d+),(-?\d+)\)', L[0])
    if not m: continue
    f = [int(x) for x in m[1].replace('C', '').split('x')]; v, k, lam = int(m[2]), int(m[3]), int(m[4]); n = k - lam
    if math.prod(f) != v or math.gcd(v, n) != 1: continue
    F = factor(n)
    if len(F) < 2: continue
    D = np.zeros(f, dtype=np.int64)
    for l in L[1:]:
        p = l.split()
        if p: D[tuple(int(x) for x in p[:-1])] = 1 if p[-1] == '+' else -1
    s0 = math.isqrt(n + lam * v); mu = lam + v - 2 * s0
    for hs in itertools.product(*[[d for d in range(1, a + 1) if a % d == 0] for a in f]):
        vH = math.prod(hs)
        if vH == 1 or math.gcd(vH, n) != 1: continue
        fH = tuple(h for h in hs if h > 1); ax = [i for i, h in enumerate(hs) if h > 1]
        DH = np.zeros(fH, dtype=np.int64)
        for x in zip(*np.nonzero(D)): DH[tuple(x[i] % hs[i] for i in ax)] += D[x]
        G = Grp(fH); a = DH.ravel(); s = int(a.sum()); sig = (G.co * a[:, None]).sum(0)
        g = [(-int(sig[j]) * pow(s % fH[j], -1, fH[j])) % fH[j] for j in range(len(fH))]
        an = np.roll(DH, g, axis=tuple(range(len(fH)))).ravel()
        st['cases'] += 1; K = v // vH
        for r in range(1, len(F)):
            for P in itertools.combinations(sorted(F), r):
                MP = None
                for p in P:
                    c = cyc(p, G.ex); MP = c if MP is None else MP & c
                st['P'] += 1
                bad = [t for t in MP if not (an[G.perm(t)] == an).all()]
                if bad:
                    st['refuse'] += 1; n1 = math.prod(p ** F[p] for p in P)
                    ex_rows.append((os.path.basename(fn), L[0], fH, P, f"n1={n1} K*mu={K * mu} pos_would_fire={n1 > K * mu}", bad[:3]))
print(st)
for e in ex_rows[:12]: print(e)
print('pos would (wrongly) fire on a refuse case:', sum('True' in e[4] for e in ex_rows))
