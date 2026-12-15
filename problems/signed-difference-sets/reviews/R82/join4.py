"""Independent Angle-4 join for p = 3 not self-conjugate, V = Z_r: contraction list (C10, M = <3> ∩ <q>, centre 0, sum +s),
channel placements (zp.channels about 0, all translates), F1 filter, then exhaustive / meet-in-the-middle F2:
f(u, x) = (sum_L l_{L,x}(L(u)) - X_0(x)) / 3 integral with |f| <= 1."""
import sys, math, itertools, collections
import numpy as np
from zp import *
p = 3
def factor(n):
    out = []; d = 2
    while d * d <= n:
        if n % d == 0: out.append(d)
        while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out
def contractions(r, n, lam, s):
    M = powers(p, r)
    for q in factor(n):
        if q != p: M &= powers(q % r, r)
    orbs = []; seen = set()
    for x in range(r):
        if x not in seen:
            o = sorted({x * u % r for u in M}); seen |= set(o); orbs.append(o)
    Q = n + 9 * lam; out = []
    def rec(i, X, sm, sq):
        if i == len(orbs):
            if sm != s or sq != Q: return
            if all(sum(X[x] * X[(x + g) % r] for x in range(r)) == 9 * lam for g in range(1, r)): out.append(list(X))
            return
        rest = sum(len(o) for o in orbs[i + 1:])
        for v in range(-9, 10):
            if sq + len(orbs[i]) * v * v > Q or abs(s - sm - len(orbs[i]) * v) > 9 * rest: continue
            for x in orbs[i]: X[x] = v
            rec(i + 1, X, sm + len(orbs[i]) * v, sq + len(orbs[i]) * v * v)
        for x in orbs[i]: X[x] = 0
    rec(0, [0] * r, 0, 0)
    return out, len(M)
DIRS = [(1, 0), (0, 1), (1, 1), (1, 2)]
PTS = [(a, b) for a in range(p) for b in range(p)]
def run(r, v, k, lam, mitm_cap=2000):
    n = k - lam; s = math.isqrt(n + lam * v); assert s * s == n + lam * v
    T = tgroup(p, r, [q for q in factor(n // 9)])
    found, leaves, capped = channels(p, r, n, T, p)
    assert not capped
    plc = []
    for _, Y in found:
        for c in range(r):
            plc.append([Y.get((x - c) % r, (0,) * p) for x in range(r)])
    X0s, msz = contractions(r, n, lam, s)
    print((v, k, lam), 'Z_%d' % r, '|T|', len(T), 'channels about 0', len(found), 'placements', len(plc), '|M|', msz, 'contractions', len(X0s), flush=True)
    total = 0
    for X0 in X0s:
        comp = [P for P in plc if all((sum(P[x]) - X0[x]) % p == 0 for x in range(r))]
        m = len(comp)
        if m == 0: print('  X0', sorted(collections.Counter(X0).items()), 'no F1 placement'); continue
        # contribution of a placement on direction d: array over (u, x) of l_{L,x}(L(u))
        def contrib(P, d):
            a, b = DIRS[d]; out = np.zeros((9, r), dtype=np.int64)
            for x in range(r):
                y = P[x]; c = (X0[x] - sum(y)) // p
                for i, (u1, u2) in enumerate(PTS): out[i, x] = y[(a * u1 + b * u2) % p] + c
            return out.reshape(-1)
        C = [np.array([contrib(P, d) for P in comp]) for d in range(4)]
        tgt = np.repeat(np.array(X0)[None, :], 9, axis=0).reshape(-1)
        passing = 0; integral = 0
        if m <= mitm_cap:
            tab = collections.defaultdict(list)
            for i in range(m):
                K = (C[0][i][None, :] + C[1]) % 3
                for j in range(m): tab[K[j].astype(np.int8).tobytes()].append((i, j))
            for i in range(m):
                K = (tgt[None, :] - C[2][i][None, :] - C[3]) % 3
                for j in range(m):
                    for (a, b) in tab.get(K[j].astype(np.int8).tobytes(), ()):
                        integral += 1
                        F = C[0][a] + C[1][b] + C[2][i] + C[3][j] - tgt
                        if np.all(np.abs(F) <= 3): passing += 1
        else:
            passing = None
        total += passing or 0
        print('  X0', sorted(collections.Counter(X0).items()), 'F1 placements', m, 'tuples integral mod 3', integral, 'passing F2', passing, flush=True)
    print('  total passing', total, flush=True)
if __name__ == '__main__':
    for a in sys.argv[1:]:
        r, v, k, lam = map(int, a.split(',')); run(r, v, k, lam)
