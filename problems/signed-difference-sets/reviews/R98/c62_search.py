"""C62 independent check: exhaustive meet-in-the-middle over t-orbit vectors y in {0,+-1} (C9's fixed translate) with
sum |y| w = k, sum y w = s > 0 (D -> -D), filtered by |Y^(chi_a)|^2 = n on one representative a per class of characters,
survivors verified by exact integer autocorrelation. No lattice, no mod-q split: a plain search, own code."""
import sys, math, time; sys.path.insert(0, '.')
import numpy as np
from c62_count import orbits
def half(ws, k, lo_extra):
    """All assignments of a half: arrays (w, s, code); prune w > k and w + rest_of_half + lo_extra < k."""
    W = np.zeros(1, np.int64); S = np.zeros(1, np.int64); C = np.zeros(1, np.int64)
    rest = sum(ws)
    for j, w in enumerate(ws):
        rest -= w
        W = np.concatenate([W, W + w, W + w]); S = np.concatenate([S, S + w, S - w])
        C = np.concatenate([C, C + 3 ** j, C + 2 * 3 ** j])
        keep = (W <= k) & (W + rest + lo_extra >= k)
        W, S, C = W[keep], S[keep], C[keep]
    return W, S, C
def decode(C, h):
    Y = np.zeros((len(C), h), np.int64); c = C.copy()
    for j in range(h):
        d = c % 3; Y[:, j] = np.where(d == 2, -1, d); c //= 3
    return Y
def run(v, k, lam, t, chunk=2_000_000):
    n = k - lam; s2 = k + lam * (v - 1); s = math.isqrt(s2); assert s * s == s2
    O = orbits(v, t); ws = [len(o) for o in O]; m = len(O)
    reps = [o[0] for o in O if o[0] != 0]  # character classes = t-orbits of nonzero a
    M = np.array([[sum(np.exp(2j * np.pi * a * x / v) for x in o) for a in reps] for o in O])  # m x C
    h1 = m // 2; L, Rr = list(range(h1)), list(range(h1, m))
    wL, wR = [ws[i] for i in L], [ws[i] for i in Rr]
    WL, SL, CL = half(wL, k, sum(wR)); WR, SR, CR = half(wR, k, sum(wL))
    keyR = {}
    order = np.lexsort((SR, WR)); WR, SR, CR = WR[order], SR[order], CR[order]
    bounds = np.flatnonzero(np.diff(WR * 10**7 + SR)) + 1
    starts = np.concatenate([[0], bounds]); ends = np.concatenate([bounds, [len(WR)]])
    for a, b in zip(starts, ends): keyR[(int(WR[a]), int(SR[a]))] = (a, b)
    XL_all = decode(CL, h1) @ M[L, :]
    sols = []; cands = 0
    for (wl, sl) in set(zip(WL.tolist(), SL.tolist())):
        if (k - wl, s - sl) not in keyR: continue
        a, b = keyR[(k - wl, s - sl)]
        iL = np.flatnonzero((WL == wl) & (SL == sl))
        XR = decode(CR[a:b], m - h1) @ M[Rr, :]
        XL = XL_all[iL]
        cands += len(iL) * (b - a)
        step = max(1, chunk // max(1, b - a))
        for i0 in range(0, len(iL), step):
            Z0 = XL[i0:i0 + step, 0][:, None] + XR[None, :, 0]
            ii, jj = np.nonzero(np.abs(np.abs(Z0) ** 2 - n) < 1e-6)
            for i, j in zip(ii, jj):
                z = XL[i0 + i] + XR[j]
                if np.all(np.abs(np.abs(z) ** 2 - n) < 1e-6):
                    y = np.concatenate([decode(CL[iL[i0 + i]:iL[i0 + i] + 1], h1)[0], decode(CR[a + j:a + j + 1], m - h1)[0]])
                    D = np.zeros(v, np.int64)
                    for yy, o in zip(y, O): D[o] = yy
                    A = np.array([int(np.dot(D, np.roll(D, -g))) for g in range(v)])
                    if A[0] == k and (A[1:] == lam).all(): sols.append(D)
    return cands, sols
if __name__ == '__main__':
    from c62_rows import c62_rows
    only = set(sys.argv[1:])
    for d in c62_rows():
        if only and d['id'] not in only: continue
        t0 = time.time(); c, sols = run(d['v'], d['k'], d['l'], d['t'])
        print(d['id'], (d['v'], d['k'], d['l']), 't', d['t'], 'candidates %.3e' % c, 'SDS found', len(sols), '%.0fs' % (time.time() - t0), flush=True)
