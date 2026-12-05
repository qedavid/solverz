"""Independent W search for Angle 2 rows: W in [-2,2]^V, W W^(-1) = n, sum W = +sqrt(n), constant on the orbits of
M = intersection of <q> mod w over q | n (valid after a translation since gcd(sum W, |V|) = 1). Exact integer check.
Own code: orbit order by increasing size, no node cap unless given."""
import sys, math, itertools, time
import numpy as np
import os
DESC = os.environ.get('WDESC') == '1'
from rowcheck import fac, gen_sub

def orbits(Vf, M):
    els = list(itertools.product(*[range(f) for f in Vf])); seen = set(); out = []
    for x in els:
        if x in seen: continue
        o = {tuple(t * c % f for c, f in zip(x, Vf)) for t in M}
        seen |= o; out.append(sorted(o))
    return els, out

def search(Vf, n, cap=None, tlim=None):
    w = 1
    for f in Vf: w = w * f // math.gcd(w, f)
    M = None
    for q in fac(n):
        S = gen_sub([q % w], w) if w > 1 else {0}
        M = S if M is None else M & S
    els, orbs = orbits(Vf, M)
    orbs.sort(key=len, reverse=DESC)
    sz = [len(o) for o in orbs]; R = len(orbs); r = math.isqrt(n)
    if r * r != n: return dict(M=len(M), orbits=R, nodes=0, sols=[], note='n not square')
    # suffix capacities
    cap2 = [0] * (R + 1); cap1 = [0] * (R + 1)
    for i in range(R - 1, -1, -1): cap2[i] = cap2[i + 1] + 4 * sz[i]; cap1[i] = cap1[i + 1] + 2 * sz[i]
    shape = tuple(Vf); idx = [[tuple(x) for x in o] for o in orbs]
    sols = []; nodes = 0; vals = [0] * R; t0 = time.time(); cut = [False]
    def exact(vals):
        Wv = np.zeros(shape, dtype=np.int64)
        for o, c in zip(idx, vals):
            for x in o: Wv[x] = c
        # exact periodic autocorrelation via integer loops over shifts (vectorised by np.roll)
        for d in els:
            s = int((Wv * np.roll(Wv, shift=tuple(-c for c in d), axis=tuple(range(len(shape))))).sum())
            if s != (n if not any(d) else 0): return False
        return True
    def rec(i, sq, sm):
        nonlocal nodes
        nodes += 1
        if cap and nodes > cap: cut[0] = True; return
        if tlim and nodes % 8192 == 0 and time.time() - t0 > tlim: cut[0] = True; return
        if cut[0]: return
        if i == R:
            if sq == n and sm == r and exact(vals): sols.append(list(vals))
            return
        if sq + cap2[i] < n or abs(r - sm) > cap1[i]: return
        for c in (-2, -1, 0, 1, 2):
            q = sq + sz[i] * c * c
            if q > n: continue
            # parity/size: remaining square budget n - q must be reachable with remaining sum r - sm - sz c
            vals[i] = c; rec(i + 1, q, sm + sz[i] * c)
        vals[i] = 0
    sys.setrecursionlimit(10000)
    rec(0, 0, 0)
    return dict(M=len(M), orbits=R, nodes=nodes, sols=sols, cut=cut[0])

if __name__ == '__main__':
    n = int(sys.argv[1]); Vf = [int(t) for t in sys.argv[2:]]
    res = search(Vf, n)
    print('V', Vf, 'n', n, '|M|', res['M'], 'orbits', res['orbits'], 'nodes', res['nodes'], 'cut', res.get('cut'), 'W found', len(res['sols']))
