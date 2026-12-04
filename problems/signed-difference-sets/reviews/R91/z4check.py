"""Independent Z4 x V join under FM2(i) (W(1) = W(3) after a translation in U): Y0 in L0 (centre 0), Ys and T in +-translates of L1,
W(1) = W(3) = (Y0 - Ys)/2, W(0), W(2) = (Y0 + Ys)/2 +- T, all |W| <= |U|/4, sum |W| <= k. V = Z_q cyclic."""
import sys, os, math, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
def orbit_list(q, p, total, sq, off, box):
    seen = [False] * q; orbs = []
    for x in range(q):
        if seen[x]: continue
        o = []; y = x
        while not seen[y]: seen[y] = True; o.append(y); y = y * p % q
        orbs.append(o)
    orbs.sort(key=len, reverse=True); sz = [len(o) for o in orbs]; K = len(orbs); rem = [sum(sz[t:]) for t in range(K + 1)]
    out = []; val = [0] * K
    def rec(t, rs, rq):
        if t == K:
            if rs == 0 and rq == 0:
                Y = np.zeros(q, np.int64)
                for o, z in zip(orbs, val): Y[o] = z
                F = np.fft.fft(Y); ac = np.rint(np.real(np.fft.ifft(F * np.conj(F)))).astype(np.int64)
                if ac[0] == sq and np.all(ac[1:] == off): out.append(Y)
            return
        if abs(rs) > box * rem[t] or rs * rs > rq * rem[t]: return
        zm = min(box, math.isqrt(rq // sz[t]))
        for z in range(-zm, zm + 1):
            val[t] = z; rec(t + 1, rs - z * sz[t], rq - z * z * sz[t])
        val[t] = 0
    rec(0, total, sq)
    return out
def join(q, p, m, s, lam, oU, k, want=None):
    c = oU // 4; mu0 = lam * oU // 4
    L1 = orbit_list(q, p, m, m * m, 0, oU // 2); L0 = orbit_list(q, p, s // 2, m * m + mu0, mu0, oU // 2)
    T1 = {tuple(sg * np.roll(Y, h)) for Y in L1 for h in range(q) for sg in (1, -1)}
    T1 = np.array(sorted(T1)).reshape(-1, q)
    nsol = 0; hit = False
    for Y0 in L0:
        for Ys in T1:
            if np.any((Y0 - Ys) % 2): continue
            a = (Y0 - Ys) // 2; b = (Y0 + Ys) // 2
            if np.abs(a).max() > c: continue
            ok = np.all(np.abs(b[None, :] + T1) <= c, axis=1) & np.all(np.abs(b[None, :] - T1) <= c, axis=1)
            wt = (np.abs(b[None, :] + T1) + np.abs(b[None, :] - T1)).sum(axis=1) + 2 * np.abs(a).sum()
            good = ok & (wt <= k); nsol += int(good.sum())
            if want is not None:
                for T in T1[good]:
                    if (tuple(Y0), tuple(Ys), tuple(T)) == want: hit = True
    return len(L1), len(L0), nsol, hit
if __name__ == '__main__':
    from rows import load
    ids = sys.argv[1].split(',')
    for r in load():
        if r['id'] not in ids: continue
        assert len(r['V']) == 1 and r['sc2'] and r['f'] % 2 == 1 and r['p'] % 4 == 3
        l1, l0, ns, _ = join(r['oV'], r['p'], r['m'], r['s'], r['lam'], r['oU'], r['k'])
        print(r['id'], (r['v'], r['k'], r['lam']), 'U', r['U'], 'V', r['V'], 'm', r['m'], 'f', r['f'], '|L1|', l1, '|L0|', l0, 'join solutions', ns, flush=True)
