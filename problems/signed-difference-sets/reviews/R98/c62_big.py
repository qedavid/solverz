"""c62_search with an outer loop over the values on the f largest-index orbits (memory / f-fold split)."""
import sys, math, time, itertools; sys.path.insert(0, '.')
import numpy as np
from c62_count import orbits
from c62_search import half, decode
def run_big(v, k, lam, t, f, chunk=2_000_000):
    n = k - lam; s = math.isqrt(k + lam * (v - 1))
    O = orbits(v, t); ws = [len(o) for o in O]; m = len(O)
    reps = [o[0] for o in O if o[0] != 0]
    M = np.array([[sum(np.exp(2j * np.pi * a * x / v) for x in o) for a in reps] for o in O])
    P = list(range(m - f, m)); rest = list(range(m - f))
    h1 = len(rest) // 2; L, Rr = rest[:h1], rest[h1:]
    wL, wR = [ws[i] for i in L], [ws[i] for i in Rr]
    WL0, SL0, CL0 = half(wL, k, sum(wR) + sum(ws[i] for i in P))
    XL0 = decode(CL0, len(L)) @ M[L, :]
    cands = 0; sols = []
    for pv in itertools.product((-1, 0, 1), repeat=f):
        wp = sum(ws[i] * abs(y) for i, y in zip(P, pv)); sp = sum(ws[i] * y for i, y in zip(P, pv))
        kk, ss = k - wp, s - sp
        if kk < 0: continue
        XP = np.array(pv, float) @ M[P, :]
        WR, SR, CR = half(wR, kk, sum(wL))
        if len(WR) == 0: continue
        o = np.lexsort((SR, WR)); WR, SR, CR = WR[o], SR[o], CR[o]
        bnd = np.flatnonzero(np.diff(WR * 10**7 + SR)) + 1
        st = np.concatenate([[0], bnd]); en = np.concatenate([bnd, [len(WR)]])
        keyR = {(int(WR[a]), int(SR[a])): (a, b) for a, b in zip(st, en)}
        for (wl, sl) in set(zip(WL0.tolist(), SL0.tolist())):
            if (kk - wl, ss - sl) not in keyR: continue
            a, b = keyR[(kk - wl, ss - sl)]
            iL = np.flatnonzero((WL0 == wl) & (SL0 == sl))
            XR = decode(CR[a:b], len(Rr)) @ M[Rr, :] + XP
            XL = XL0[iL]; cands += len(iL) * (b - a)
            step = max(1, chunk // max(1, b - a))
            for i0 in range(0, len(iL), step):
                Z0 = XL[i0:i0 + step, 0][:, None] + XR[None, :, 0]
                ii, jj = np.nonzero(np.abs(np.abs(Z0) ** 2 - n) < 1e-6)
                for i, j in zip(ii, jj):
                    z = XL[i0 + i] + XR[j]
                    if np.all(np.abs(np.abs(z) ** 2 - n) < 1e-6):
                        y = list(decode(CL0[iL[i0 + i]:iL[i0 + i] + 1], len(L))[0]) + list(decode(CR[a + j:a + j + 1], len(Rr))[0]) + list(pv)
                        D = np.zeros(v, np.int64)
                        for yy, oo in zip(y, O): D[oo] = yy
                        A = np.array([int(np.dot(D, np.roll(D, -g))) for g in range(v)])
                        if A[0] == k and (A[1:] == lam).all(): sols.append(D)
    return cands, sols
if __name__ == '__main__':
    from c62_rows import c62_rows
    f = int(sys.argv[1]); only = set(sys.argv[2:])
    for d in c62_rows():
        if d['id'] not in only: continue
        t0 = time.time(); c, sols = run_big(d['v'], d['k'], d['l'], d['t'], f)
        print(d['id'], (d['v'], d['k'], d['l']), 't', d['t'], 'f', f, 'candidates %.3e' % c, 'SDS found', len(sols), '%.0fs' % (time.time() - t0), flush=True)
