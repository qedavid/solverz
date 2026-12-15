"""c62_search for the big rows: L = first hL orbits enumerated once (only character class 0 kept), outer loop over the
values of f orbits, R = the remaining orbits per outer value; survivors of class 0 get all classes, then exact check."""
import sys, math, time, itertools; sys.path.insert(0, '.')
import numpy as np
from c62_count import orbits
from c62_search import half, decode
def run_big(v, k, lam, t, hL, f, chunk=4_000_000):
    n = k - lam; s = math.isqrt(k + lam * (v - 1))
    O = orbits(v, t); ws = [len(o) for o in O]; m = len(O)
    reps = [o[0] for o in O if o[0] != 0]
    M = np.array([[sum(np.exp(2j * np.pi * a * x / v) for x in o) for a in reps] for o in O])
    L = list(range(hL)); P = list(range(hL, hL + f)); Rr = list(range(hL + f, m))
    wL, wP, wR = [ws[i] for i in L], [ws[i] for i in P], [ws[i] for i in Rr]
    WL, SL, CL = half(wL, k, sum(wP) + sum(wR))
    o = np.lexsort((SL, WL)); WL, SL, CL = WL[o], SL[o], CL[o]
    XL = (decode(CL, hL) @ M[L, 0]) if len(CL) < 3_000_000 else np.concatenate([decode(CL[i:i + 1_000_000], hL) @ M[L, 0] for i in range(0, len(CL), 1_000_000)])
    bnd = np.flatnonzero(np.diff(WL * 10**7 + SL)) + 1
    st = np.concatenate([[0], bnd]); en = np.concatenate([bnd, [len(WL)]])
    keyL = {(int(WL[a]), int(SL[a])): (a, b) for a, b in zip(st, en)}
    cands = 0; surv = 0; sols = []
    for pv in itertools.product((-1, 0, 1), repeat=f):
        wp = sum(w * abs(y) for w, y in zip(wP, pv)); sp = sum(w * y for w, y in zip(wP, pv))
        if wp > k: continue
        WR, SR, CR = half(wR, k - wp, sum(wL))
        if len(WR) == 0: continue
        XR = decode(CR, len(Rr)) @ M[Rr, 0] + np.array(pv, float) @ M[P, 0]
        for wr, sr in set(zip(WR.tolist(), SR.tolist())):
            key = (k - wp - wr, s - sp - sr)
            if key not in keyL: continue
            a, b = keyL[key]; jR = np.flatnonzero((WR == wr) & (SR == sr))
            cands += (b - a) * len(jR)
            step = max(1, chunk // len(jR))
            for i0 in range(a, b, step):
                Z = XL[i0:min(b, i0 + step), None] + XR[None, jR]
                ii, jj = np.nonzero(np.abs(np.abs(Z) ** 2 - n) < 1e-6)
                for i, j in zip(ii, jj):
                    surv += 1
                    y = np.concatenate([decode(CL[i0 + i:i0 + i + 1], hL)[0], np.array(pv), decode(CR[jR[j]:jR[j] + 1], len(Rr))[0]])
                    z = y @ M
                    if np.all(np.abs(np.abs(z) ** 2 - n) < 1e-6):
                        D = np.zeros(v, np.int64)
                        for yy, oo in zip(y, O): D[oo] = yy
                        A = np.array([int(np.dot(D, np.roll(D, -g))) for g in range(v)])
                        if A[0] == k and (A[1:] == lam).all(): sols.append(D)
    return cands, surv, sols
if __name__ == '__main__':
    from c62_rows import c62_rows
    hL, f = int(sys.argv[1]), int(sys.argv[2]); only = sys.argv[3:]
    for d in c62_rows():
        if d['id'] not in only: continue
        t0 = time.time(); c, sv, sols = run_big(d['v'], d['k'], d['l'], d['t'], hL, f)
        print(d['id'], (d['v'], d['k'], d['l']), 't', d['t'], 'hL', hL, 'f', f, 'candidates %.3e' % c, 'class-0 survivors', sv, 'SDS found', len(sols), '%.0fs' % (time.time() - t0), flush=True)
