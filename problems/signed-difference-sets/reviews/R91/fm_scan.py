"""FM1/FM2 on every stored set: for each odd prime p | n with p not dividing v, P = p-part of n, N = n/P, t = p^f (f = ord_expV p):
R = (D^(t) D^(-1) - lam G)/P must be integral; if N is a power of 2 and 2 is self-conjugate mod exp V, R must lie on U x {0}.
If t = 3 mod 4: every cyclic Z4 quotient has W(1)=W(3) or W(0)=W(2). If t = 5 mod 8: every Z8 quotient has W(i)=W(i+4) for all odd i
or for all even i."""
import sys, os, glob, itertools, math, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from obj import load
from rows import order, sc
def conv_corr(A, B):  # (A B^(-1))(g) = sum_h A(h+g) B(h)
    return np.rint(np.real(np.fft.ifftn(np.fft.fftn(A) * np.conj(np.fft.fftn(B))))).astype(np.int64)
tot = dict(tested=0, nonint=0, offU=0, z4=0, z4bad=0, z8=0, z8bad=0, tnontriv=0)
for fn in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'objects', 'O*.txt'))):
    name = os.path.basename(fn)[:-4]; o = load(name); D = o['D']; Uf, Vf = o['Uf'], o['Vf']
    v, k, lam = o['v'], o['k'], o['lam']; n = k - lam
    if n <= 0 or not Uf: continue
    w = 1
    for d in Vf: w = w * d // math.gcd(w, d)
    eU = max(Uf)
    for p in [d for d in range(3, n + 1, 2) if n % d == 0 and all(d % e for e in range(2, int(d ** .5) + 1))]:
        if v % p == 0: continue
        P = 1
        while n % (P * p) == 0: P *= p
        N = n // P; f = order(p, w); t = pow(p, f, eU * w)
        # D^(t)(g) = D(t^{-1} g): build by mapping index g -> t g
        Dt = np.zeros_like(D)
        for idx in itertools.product(*[range(s) for s in D.shape]):
            Dt[tuple((t * i) % s for i, s in zip(idx, D.shape))] = D[idx]
        C = conv_corr(Dt, D) - lam
        tot['tested'] += 1
        if np.any(C % P): tot['nonint'] += 1; print(name, 'p', p, 'R not integral'); continue
        R = C // P
        tU = pow(p, f, eU); tot["tnontriv"] += (tU != 1)
        print(name, o["facs"], (v, k, lam), "p", p, "N", N, "V", Vf, "f", f, "tU", tU, "eU", eU, "2sc", sc(2, w), "R support", int((R != 0).sum()))
        if N & (N - 1) == 0 and sc(2, w):
            Vax = tuple(range(len(Uf), D.ndim))
            off = R.copy(); off[(slice(None),) * len(Uf) + (0,) * len(Vf)] = 0
            if np.any(off): tot['offU'] += 1; print(name, 'p', p, 'R off U x {0}', 'N', N)
        # cyclic quotients of U of order 4 / 8 via characters
        Us = list(itertools.product(*[range(s) for s in Uf])); q = math.prod(Vf) if Vf else 1
        Dm = D.reshape(len(Us), q)
        for A in (4, 8):
            if eU < A: continue
            cond = (A == 4 and tU % 4 == 3) or (A == 8 and tU % 8 == 5)
            if not cond: continue
            for rc in itertools.product(*[range(s) for s in Uf]):
                if max(s // math.gcd(a, s) for a, s in zip(rc, Uf)) != A: continue
                rho = [sum(a * u * A // s for a, u, s in zip(rc, us, Uf)) % A for us in Us]
                W = np.zeros((A, q), np.int64)
                for j in range(len(Us)): W[rho[j]] += Dm[j]
                if A == 4:
                    tot['z4'] += 1; ok = np.array_equal(W[1], W[3]) or np.array_equal(W[0], W[2])
                    if not ok: tot['z4bad'] += 1; print(name, 'p', p, 'Z4 quotient', rc, 'FAILS FM2(i)')
                else:
                    tot['z8'] += 1
                    ok = all(np.array_equal(W[i], W[i + 4]) for i in (1, 3)) or all(np.array_equal(W[i], W[i + 4]) for i in (0, 2))
                    if not ok: tot['z8bad'] += 1; print(name, 'p', p, 'Z8 quotient', rc, 'FAILS FM2(ii)')
print(tot)
