"""Complete integer (no box) test of K3 and S2 on V = product of cyclic odd groups, n = R^2.
Every integer X with |chi(X)|^2 = n for chi != 1 is Y + m*V with |Y(x)| <= R (|X(x) - s/w| <= (w-1)R/w < R),
and by C9 (exists_translate_fixed_of_autocorr') has a translate fixed by M_V. So: enumerate M_V-fixed Y in
[-R, R]^orbits with |chi(Y)|^2 = n (chi != 1), exact autocorrelation check, then X = Y + mV for every m
(only the parity of m and s mod 2w matter for K3), W = Y + mV with sum +-R. For every pair (X, W(.+z)) with equal
odd support S != 0 and X X* != n (lambda != 0): K3 (s = +-R mod 2w when its hypotheses hold) and S2 (h = g on every
Sylow part P with all primes of n sc, t in M_V with t != 1 mod p, L cap P = 0).
usage: python intk3.py R m1 m2 ...  (cyclic factors of V)"""
import sys, itertools, math, cmath
import numpy as np
from math import gcd
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rows import factor, sc, powers, lcm, phi, mult_order

R = int(sys.argv[1]); mods = [int(x) for x in sys.argv[2:]]
n = R * R
V = list(itertools.product(*[range(m) for m in mods])); w = len(V)
idx = {x: i for i, x in enumerate(V)}
expV = 1
for m in mods: expV = lcm(expV, m)
assert gcd(n, w) == 1
M = None
for q in factor(n): M = powers(q, expV) if M is None else M & powers(q, expV)
M = sorted(M)
mul = lambda t, x: tuple(t * a % m for a, m in zip(x, mods))
add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, mods))
seen = set(); orbits = []
for x in V:
    if x in seen: continue
    o = sorted({mul(t, x) for t in M}); seen |= set(o); orbits.append(o)
O = len(orbits)
# characters: one per M-orbit of nontrivial characters (character j <-> element of V)
chars = []
seenc = set()
for j in V:
    if not any(j) or j in seenc: continue
    seenc |= {mul(t, j) for t in M}; chars.append(j)
# matrix: char value of the orbit indicator
A = np.array([[sum(cmath.exp(2j * math.pi * sum(a * b / m for a, b, m in zip(j, x, mods))) for x in o) for o in orbits]
              for j in chars])
vals = np.arange(-R, R + 1)
sols = []
total = (2 * R + 1) ** O
print(f'V={mods} w={w} n={n} |M|={len(M)} orbits={O} chars={len(chars)} grid={total}', flush=True)
CH = 2_000_000
for start in range(0, total, CH):
    ids = np.arange(start, min(total, start + CH), dtype=np.int64)
    G = np.empty((len(ids), O), dtype=np.int64)
    rem = ids.copy()
    for i in range(O):
        G[:, i] = vals[rem % (2 * R + 1)]; rem //= (2 * R + 1)
    ok = np.ones(len(ids), bool)
    for c in range(len(chars)):
        z = G[ok] @ A[c]
        ok2 = np.abs(np.abs(z) ** 2 - n) < 1e-6
        tmp = np.flatnonzero(ok); ok[tmp[~ok2]] = False
    for row in G[ok]:
        Y = [0] * w
        for i, o in enumerate(orbits):
            for x in o: Y[idx[x]] = int(row[i])
        sols.append(Y)
def autoc(X, y):
    return sum(X[idx[x]] * X[idx[add(x, y)]] for x in V)
good = []
for Y in sols:
    sY = sum(Y)
    mu = autoc(Y, V[1]) if w > 1 else 0
    if all(autoc(Y, y) == mu for y in V[1:]) and autoc(Y, V[0]) == n + mu:
        good.append(Y)
print('fixed Y in box with |chi|^2 = n:', len(sols), 'exact:', len(good), flush=True)
# W list: Y + mV with sum = +-R (m integer)
Ws = []
for Y in good:
    sY = sum(Y)
    for tgt in (R, -R):
        if (tgt - sY) % w == 0:
            m = (tgt - sY) // w
            Ws.append([y + m for y in Y])
Ws = [list(t) for t in {tuple(W) for W in Ws}]
oddW = [W for W in Ws if any(x % 2 for x in W)]
print('W (fixed):', len(Ws), 'odd:', len(oddW), flush=True)
# K3 hypotheses
ps = list(factor(w)); e2 = round(math.log(n, 4)) if n & (n - 1) == 0 and round(math.log(n, 4)) ** 0 else None
pw = n
isfour = False
k = 0
while pw % 4 == 0: pw //= 4; k += 1
isfour = (pw == 1)
k3 = False
if isfour and len(ps) == 2:
    p, q = ps
    eA = max(p ** factor(m).get(p, 0) for m in mods); eB = max(q ** factor(m).get(q, 0) for m in mods)
    k3 = sc(2, eA) and sc(2, eB)
    i = 1
    while k3 and eA % p ** i == 0:
        j = 1
        while eB % q ** j == 0:
            d = p ** i * q ** j
            if not (sc(2, d) or phi(d) // mult_order(2, d) == 2): k3 = False
            j += 1
        i += 1
print('K3 hypotheses:', k3, flush=True)
# Sylow parts usable by S2
parts = []
for p in ps:
    pe = [p ** factor(m).get(p, 0) for m in mods]
    if all(sc(qq, max(pe)) for qq in factor(n)) and any(t % p != 1 for t in M):
        parts.append((p, pe))
def spike(F, pe, sizeP):
    C = {}
    for x in V:
        key = tuple(a % b for a, b in zip(x, pe)); C[key] = C.get(key, 0) + F[idx[x]]
    vs = sorted(C.values())
    base = vs[len(vs) // 2] if sizeP > 2 else None
    odd_ = [key for key in C if C[key] != base]
    assert len(odd_) == 1 and abs(C[odd_[0]] - base) == R, (C, base)
    return odd_[0], C[odd_[0]] - base, base
viol = []; npairs = 0; nontriv = 0; s2checked = 0
for Y in good:
    sY = sum(Y)
    for par in (0, 1):
        X = [y + par for y in Y]
        Sx = frozenset(x for x in V if X[idx[x]] % 2)
        if not Sx: continue
        for W in oddW:
            for z in V:
                Wz = [W[idx[add(x, z)]] for x in V]
                Sw = frozenset(x for x in V if Wz[idx[x]] % 2)
                if Sw != Sx: continue
                # lambda != 0 for all but at most two m; s = sY + par*w + 2*m'*w
                npairs += 1
                diff = [a - b for a, b in zip(X, Wz)]
                if len(set(diff)) > 1 and len(set(a + b for a, b in zip(X, Wz))) > 1: nontriv += 1
                if k3:
                    s0 = (sY + par * w) % (2 * w)
                    if s0 not in ((R) % (2 * w), (-R) % (2 * w)): viol.append(('K3', Y, par, W, z))
                L = [g for g in V if all(add(x, g) in Sx for x in Sx)]
                for p, pe in parts:
                    sizeP = math.prod(pe)
                    if any(any(a % b for a, b in zip(g, pe)) for g in L): continue
                    s2checked += 1
                    h = spike(X, pe, sizeP)[0]; g_ = spike(Wz, pe, sizeP)[0]
                    if h != g_: viol.append(('S2', p, Y, par, W, z))
print(f'pairs (X, W translate) with equal odd support: {npairs}; not X = +-W + const: {nontriv}; '
      f'S2 instances checked: {s2checked}; violations: {len(viol)}')
for v_ in viol[:5]: print(v_)
