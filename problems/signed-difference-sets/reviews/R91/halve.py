"""Independent search for the halved contraction Z on Q = Z_A x Z_q (H2/H3): integer, |Z| <= box, sum s/2, flat autocorrelation
m^2 delta + mu, fixed by y -> p y (centre moved to 0 by translating D). Exhaustive (no cap); counts nodes and solutions."""
import sys, math, numpy as np
def orbits(A, q, p):
    seen = np.zeros((A, q), bool); orbs = []
    for i in range(A):
        for x in range(q):
            if seen[i, x]: continue
            o = []; a, b = i, x
            while not seen[a, b]: seen[a, b] = True; o.append((a, b)); a, b = (p * a) % A, (p * b) % q
            orbs.append(o)
    return orbs
def search(A, q, p, box, total, mu, m, limit=None):
    orbs = orbits(A, q, p); orbs.sort(key=len, reverse=True)
    sz = [len(o) for o in orbs]; K = len(orbs)
    rem = [sum(sz[t:]) for t in range(K + 1)]
    sols = []; nodes = 0; val = [0] * K
    target_sq = m * m + mu
    def check():
        Z = np.zeros((A, q))
        for o, z in zip(orbs, val):
            for y in o: Z[y] = z
        F = np.fft.fft2(Z); P = np.abs(F) ** 2
        P0 = P[0, 0]; P[0, 0] = m * m
        return np.allclose(P, m * m, atol=1e-6), Z
    stack = [(0, total, target_sq)]
    def rec(t, rs, rq):
        nonlocal nodes
        nodes += 1
        if t == K:
            if rs == 0 and rq == 0:
                ok, Z = check()
                if ok: sols.append(Z.astype(int))
            return
        if abs(rs) > box * rem[t] or rs * rs > rq * rem[t]: return
        s = sz[t]; zm = min(box, math.isqrt(rq // s))
        for z in range(-zm, zm + 1):
            val[t] = z; rec(t + 1, rs - z * s, rq - z * z * s)
        val[t] = 0
    rec(0, total, target_sq)
    return sols, nodes, K
if __name__ == '__main__':
    A, q, p, box, total, mu, m = [int(x) for x in sys.argv[1:8]]
    sols, nodes, K = search(A, q, p, box, total, mu, m)
    print('Q = Z%d x Z%d p %d box %d sum %d mu %d m %d: orbits %d nodes %d solutions %d' % (A, q, p, box, total, mu, m, K, nodes, len(sols)))
