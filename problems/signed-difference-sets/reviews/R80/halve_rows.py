"""Run halve.search on every 2-sc row with exp U >= 8, V cyclic, |V| <= 40 (the ideator's 89); node cap per key."""
import sys, os, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import halve
from rows import load
CAP = int(sys.argv[1]) if len(sys.argv) > 1 else 20_000_000
class Cut(Exception): pass
def capped(A, q, p, box, total, mu, m):
    orig = halve.search
    # node cap via a wrapper around rec: re-implemented with a counter check
    orbs = halve.orbits(A, q, p); orbs.sort(key=len, reverse=True)
    sz = [len(o) for o in orbs]; K = len(orbs); rem = [sum(sz[t:]) for t in range(K + 1)]
    import numpy as np
    sols = []; nodes = [0]; val = [0] * K
    def check():
        Z = np.zeros((A, q))
        for o, z in zip(orbs, val):
            for y in o: Z[y] = z
        P = np.abs(np.fft.fft2(Z)) ** 2; P[0, 0] = m * m
        return np.allclose(P, m * m, atol=1e-6)
    def rec(t, rs, rq):
        nodes[0] += 1
        if nodes[0] > CAP: raise Cut
        if t == K:
            if rs == 0 and rq == 0 and check(): sols.append(tuple(val))
            return
        if abs(rs) > box * rem[t] or rs * rs > rq * rem[t]: return
        s = sz[t]; zm = min(box, math.isqrt(rq // s))
        for z in range(-zm, zm + 1):
            val[t] = z; rec(t + 1, rs - z * s, rq - z * z * s)
        val[t] = 0
    try:
        rec(0, total, m * m + mu); cut = False
    except Cut: cut = True
    return len(sols), nodes[0], K, cut
R = [r for r in load() if r['sc2'] and r['eU'] >= 8 and len(r['V']) == 1 and r['oV'] <= 40]
R.sort(key=lambda r: (r["oV"], r["oU"]))
ONLY = set(sys.argv[2].split(",")) if len(sys.argv) > 2 else None
if ONLY: R = [r for r in R if r["id"] in ONLY]
print(len(R), 'rows', flush=True)
memo = {}; dead = []; cutn = 0
for r in R:
    A = r['eU'] // 2; box = r['oU'] // r['eU']
    if (r['lam'] * r['oU']) % (2 * r['eU']): print(r['id'], 'mu not integral'); continue
    mu = r['lam'] * r['oU'] // (2 * r['eU'])
    key = (A, r['oV'], r['p'], box, r['s'] // 2, mu, r['m'])
    if key not in memo:
        t0 = time.time(); memo[key] = capped(*key); memo[key] += (round(time.time() - t0, 1),)
    ns, nodes, K, cut, sec = memo[key]
    if cut: cutn += 1
    if ns == 0 and not cut: dead.append(r['id'])
    print(r['id'], (r['v'], r['k'], r['lam']), 'U', r['U'], 'V', r['V'], 'm', r['m'], 'Q=Z%dxZ%d' % (A, r['oV']), 'box', box, 'mu', mu,
          'orbits', K, 'nodes', nodes, 'sols', ns, 'CUT' if cut else '', 'DEAD' if (ns == 0 and not cut) else '', sec, 's', flush=True)
print('dead', len(dead), 'cut', cutn, 'of', len(R)); print('DEAD', ' '.join(dead))
