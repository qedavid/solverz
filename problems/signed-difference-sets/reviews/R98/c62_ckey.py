"""C62 search keyed by the contraction to Z_d (d | v): the fixed translate's contraction h is t-invariant with
autocorrelation k + lam(v/d - 1) at 0 and lam v/d elsewhere; S = all such h (exhaustive). Meet in the middle on
(weight, h) with an outer loop over f orbits; matches get every character class, then the exact check."""
import sys, math, time, itertools; sys.path.insert(0, '.')
import numpy as np
from c62_count import orbits
from c62_search import half, decode
def valid_h(v, k, lam, t, d, s):
    c = v // d; Od = orbits(d, t % d); best = []
    assert Od[0] == [0]
    for rest in itertools.product(range(-c, c + 1), repeat=len(Od) - 1):
        x0 = s - sum(x * len(o) for x, o in zip(rest, Od[1:]))
        if abs(x0) > c: continue
        vals = (x0,) + rest
        h = np.zeros(d, np.int64)
        for x, o in zip(vals, Od): h[o] = x
        if h.sum() != s: continue
        A = [int(np.dot(h, np.roll(h, -g))) for g in range(d)]
        if A[0] == k + lam * (c - 1) and all(a == lam * c for a in A[1:]): best.append(h)
    return best
def run_ckey(v, k, lam, t, d, hL, f, chunk=4_000_000):
    n = k - lam; s = math.isqrt(k + lam * (v - 1))
    O = orbits(v, t); ws = [len(o) for o in O]; m = len(O)
    reps = [o[0] for o in O if o[0] != 0]
    M = np.array([[sum(np.exp(2j * np.pi * a * x / v) for x in o) for a in reps] for o in O])
    CV = np.array([[sum(1 for x in o if x % d == i) for i in range(d)] for o in O], np.int64)  # orbit -> Z_d counts
    S = valid_h(v, k, lam, t, d, s)
    L = list(range(hL)); P = list(range(hL, hL + f)); Rr = list(range(hL + f, m))
    wL, wP, wR = [ws[i] for i in L], [ws[i] for i in P], [ws[i] for i in Rr]
    WL, SL, CL = half(wL, k, sum(wP) + sum(wR))
    HL = np.concatenate([decode(CL[i:i + 1_000_000], hL) @ CV[L] for i in range(0, len(CL), 1_000_000)])
    base = 2 * (v // d) + 2 * v + 1
    def enc(W, H):
        key = W.copy()
        for i in range(d): key = key * base + (H[:, i] + v)
        return key
    KL = enc(WL, HL); del HL; o = np.argsort(KL); KL, CLs = KL[o], CL[o]
    cands = 0; sols = []
    for pv in itertools.product((-1, 0, 1), repeat=f):
        wp = sum(w * abs(y) for w, y in zip(wP, pv))
        if wp > k: continue
        WR, SR, CR = half(wR, k - wp, sum(wL))
        if len(WR) == 0: continue
        YR = decode(CR, len(Rr)); HR = YR @ CV[Rr] + np.array(pv) @ CV[P]
        for h in S:
            need = enc(k - wp - WR, h[None, :] - HR)
            lo = np.searchsorted(KL, need, 'left'); hi = np.searchsorted(KL, need, 'right')
            for j in np.flatnonzero(hi > lo):
                cands += int(hi[j] - lo[j])
                yR = np.concatenate([np.array(pv), YR[j]])
                YLm = decode(CLs[lo[j]:hi[j]], hL)
                Z = YLm @ M[L] + yR @ M[P + Rr]
                ok = np.all(np.abs(np.abs(Z) ** 2 - n) < 1e-6, axis=1)
                for i in np.flatnonzero(ok):
                    y = np.concatenate([YLm[i], yR]); D = np.zeros(v, np.int64)
                    for yy, oo in zip(y, O): D[oo] = yy
                    A = np.array([int(np.dot(D, np.roll(D, -g))) for g in range(v)])
                    if A[0] == k and (A[1:] == lam).all(): sols.append(D)
    return len(S), cands, sols
if __name__ == '__main__':
    from c62_rows import c62_rows
    d, hL, f = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); only = sys.argv[4:]
    for r in c62_rows():
        if r['id'] not in only: continue
        t0 = time.time(); nS, c, sols = run_ckey(r['v'], r['k'], r['l'], r['t'], d, hL, f)
        print(r['id'], (r['v'], r['k'], r['l']), 't', r['t'], 'd', d, 'valid contractions', nS, 'matched vectors %.3e' % c, 'SDS found', len(sols), '%.0fs' % (time.time() - t0), flush=True)
