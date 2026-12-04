"""Independent recomputation of the real level on C2^2 x V (Angle C's 58 kills come from it).
Channels on the quotient: Y0 (sum s/2, Y0 Y0^(-1) = m^2 + (lam|U|/4) V) and Y1, Y2, Y3 (sum +-m, YY^(-1) = m^2),
each constant on the orbits of x -> px about some centre. WLOG Y0 is centred at 0; Y1..Y3 are any signed translates.
D'_e = (Y0 +- Y1 +- Y2 +- Y3)/2 must be integral in [-c, c], c = |U|/4. Decoupled test: with a = Y0 + Y1,
b = Y0 - Y1, the four bounds are |a| + |Y2 + Y3| <= 2c and |b| + |Y2 - Y3| <= 2c coordinatewise; parity
Y3 = Y0 + Y1 + Y2 mod 2. Lists: own enumeration (orbits by increasing size, no cap), autocorrelation by FFT."""
import itertools, math, sys
import numpy as np

def orbits(Vf, p):
    els = list(itertools.product(*[range(f) for f in Vf])) if Vf else [()]
    idx = {x: i for i, x in enumerate(els)}
    seen, orbs = set(), []
    for x in els:
        if x in seen: continue
        o, y = [], x
        while y not in seen:
            seen.add(y); o.append(idx[y]); y = tuple(a * p % f for a, f in zip(y, Vf))
        orbs.append(o)
    return els, orbs

def autocorr(vec, Vf):
    A = vec.reshape(Vf) if Vf else vec.reshape(1)
    F = np.fft.fftn(A)
    return np.rint(np.real(np.fft.ifftn(F * np.conj(F)))).astype(np.int64).ravel()

def enum_list(Vf, orbs, N, total, sq, off, bound):
    orbs = sorted(orbs, key=len)
    sizes = [len(o) for o in orbs]
    rest = [sum(sizes[j:]) for j in range(len(sizes) + 1)]
    out = []
    def rec(j, rs, rq, z):
        if j == len(orbs):
            if rs == 0 and rq == 0:
                vec = np.zeros(N, dtype=np.int64)
                for o, val in zip(orbs, z): vec[o] = val
                ac = autocorr(vec, Vf)
                if ac[0] == sq and (ac[1:] == off).all(): out.append(vec)
            return
        if rq < 0 or rs * rs > rq * rest[j]: return
        zmax = min(bound, math.isqrt(rq // sizes[j]))
        for val in range(-zmax, zmax + 1):
            z.append(val); rec(j + 1, rs - val * sizes[j], rq - val * val * sizes[j], z); z.pop()
    rec(0, total, sq, [])
    return out

def translates(vec, Vf, els):
    A = vec.reshape(Vf) if Vf else vec.reshape(1)
    out = set()
    for h in els:
        T = np.roll(A, h, axis=tuple(range(len(Vf)))) if Vf else A
        out.add(tuple(T.ravel())); out.add(tuple((-T).ravel()))
    return out

def real_level(v, k, lam, m, p, U, Vf, verbose=False):
    s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1) and s % 4 == 2
    oU = math.prod(U); c = oU // 4
    els, orbs = orbits(Vf, p); N = len(els)
    lamp = lam * oU // 4
    L1 = enum_list(Vf, orbs, N, m, m * m, 0, oU // 2)
    L0 = enum_list(Vf, orbs, N, s // 2, m * m + lamp, lamp, oU // 2)
    C = set()
    for y in L1: C |= translates(y, Vf, els)
    C = np.array(sorted(C), dtype=np.int64).reshape(-1, N)
    if len(L0) == 0 or len(C) == 0: return len(L1), len(L0), 0
    P2, P3 = np.meshgrid(np.arange(len(C)), np.arange(len(C)), indexing="ij")
    P2 = P2.ravel(); P3 = P3.ravel()
    S = np.abs(C[P2] + C[P3]); Dd = np.abs(C[P2] - C[P3]); Par = (C[P2] + C[P3]) & 1
    sols = 0
    for y0 in L0:
        for y1 in C:
            A = 2 * c - np.abs(y0 + y1); B = 2 * c - np.abs(y0 - y1)
            if (A < 0).any() or (B < 0).any(): continue
            par = (y0 + y1) & 1   # y2 + y3 = y0 + y1 mod 2
            ok = (S <= A).all(axis=1) & (Dd <= B).all(axis=1) & (Par == par).all(axis=1)
            sols += int(ok.sum())
    return len(L1), len(L0), sols

if __name__ == "__main__":
    pass
