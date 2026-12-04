"""B2/B3 on every known set: for each prime p with U = Z_p (a = 1), gcd(n', v) = 1 and I = (Z/p)^x, find the
translation u0 in U, sign eps and twist h in V with D_(g u) - D_0 = eps * (shift by h) of (D_u - D_0) for all u != 0,
g a primitive root; report eps, ord h, and B3's prediction. Own code."""
import re, os, math, itertools, glob
import numpy as np
from rowcheck import fac, order, gen_sub
OBJ = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/objects/"

def selfconj(p, m):
    if m <= 2: return True
    return any(pow(p, j, m) == m - 1 for j in range(1, m + 1))

def load(fn):
    L = open(fn).read().split('\n')
    m = re.match(r'(\S+) \((\d+),(\d+),(-?\d+)\)', L[0])
    Vf = [int(t) for t in m[1].replace('C', '').split('x')]
    v, k, lam = int(m[2]), int(m[3]), int(m[4])
    D = np.zeros(Vf, dtype=int)
    for l in L[1:]:
        t = l.split()
        if not t: continue
        D[tuple(int(c) for c in t[:-1])] = 1 if t[-1] == '+' else -1
    return Vf, v, k, lam, D

def is_sds(D, k, lam):
    F = np.fft.fftn(D.astype(float)); S = np.abs(F) ** 2
    n = k - lam
    S0 = S.flat[0]
    return int((D != 0).sum()) == k and np.allclose(np.delete(S.ravel(), 0), n) and abs(S0 - (k + lam * (D.size - 1))) < 1e-6

rows = []
for fn in sorted(glob.glob(OBJ + 'O*.txt'), key=lambda s: int(re.findall(r'O(\d+)', s)[0])):
    Vf, v, k, lam, D = load(fn)
    n = k - lam
    if n <= 0: continue
    assert is_sds(D, k, lam), fn
    for p in fac(math.gcd(v, n)):
        pf = [i for i, f in enumerate(Vf) if f % p == 0]
        if len(pf) != 1 or Vf[pf[0]] % (p * p) == 0: continue       # need Sylow p = Z_p
        n1 = n
        while n1 % p == 0: n1 //= p
        if math.gcd(n1, v) != 1: continue
        i0 = pf[0]
        Wf = [f // p if i == i0 else f for i, f in enumerate(Vf)]
        w = 1
        for f in Wf: w = w * f // math.gcd(w, f)
        I = {t for t in range(1, p)}
        for q in fac(n1): I &= gen_sub([pow(q, order(q, w), p)], p)
        if len(I) != p - 1: continue
        # slices: D_u[y] for u in Z_p, y in V (V coords: x_i0 mod f/p, others as is)
        Vshape = tuple(Wf)
        S = np.zeros((p,) + Vshape, dtype=int)
        for idx in itertools.product(*[range(f) for f in Vf]):
            u = idx[i0] % p
            y = tuple((c % Wf[i]) for i, c in enumerate(idx))
            S[(u,) + y] = D[idx]
        g = next(x for x in range(2, p + 1) if len({pow(x, j, p) for j in range(p - 1)}) == p - 1) if p > 2 else 1
        found = []
        Vels = list(itertools.product(*[range(f) for f in Wf]))
        for u0 in range(p):
            c = {u: S[(u + u0) % p] - S[u0] for u in range(1, p)}
            for h in Vels:
                for eps in (1, -1):
                    # c_{g u}(x) = eps * c_u(x + h)
                    if all(np.array_equal(c[(g * u) % p], eps * np.roll(c[u], shift=tuple(-hh for hh in h), axis=tuple(range(len(Wf))))) for u in range(1, p)):
                        oh = 1
                        while any((oh * hh) % f for hh, f in zip(h, Wf)): oh += 1
                        found.append((u0, eps, oh))
        m1 = 1
        for r, e in fac(w).items():
            if (p - 1) % r == 0: m1 *= r ** e
        rows.append((os.path.basename(fn), Vf, (v, k, lam), n, p, w, m1, selfconj(p, m1), sorted(set(found))))
for r in rows: print(r)
