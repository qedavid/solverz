"""Independent recomputation of Angle 4 (halved join) for U = Z2^r x Z_(2^a), Q = Z_N cyclic (N = 2^(a-1) |V|).
Lists: all integer vectors on Z_N fixed by y -> p y (about 0), entries in [-B, B], sum in `sums`, autocorrelation m^2 delta + mu.
DFS over the orbits of y -> p y with exact sum and sum-of-squares budget; leaves checked exactly (integers)."""
import sys, math, itertools
import numpy as np

def orbits(N, p):
    seen = [False] * N; out = []
    for x in range(N):
        if seen[x]: continue
        o = []; y = x
        while not seen[y]: seen[y] = True; o.append(y); y = (y * p) % N
        out.append(o)
    return sorted(out, key=len, reverse=True)

def acorr(z):
    N = len(z); return np.array([int(np.dot(z, np.roll(z, -g))) for g in range(N)])

def vec_list(N, p, B, m2, mu, sums):
    orb = orbits(N, p); sz = [len(o) for o in orb]; R = len(orb)
    tot = m2 + mu; out = []
    suf = [0] * (R + 1)
    for i in range(R - 1, -1, -1): suf[i] = suf[i + 1] + sz[i]
    cur = [0] * R
    def rec(i, s_left, q_left):
        if i == R:
            if q_left == 0 and s_left == 0:
                z = np.zeros(N, dtype=np.int64)
                for o, c in zip(orb, cur): z[o] = c
                a = acorr(z)
                if a[0] == m2 + mu and np.all(a[1:] == mu): out.append(z)
            return
        rest = suf[i + 1]
        for c in range(-B, B + 1):
            q2 = q_left - sz[i] * c * c
            if q2 < 0: continue
            s2 = s_left - sz[i] * c
            if abs(s2) > B * rest: continue
            # Cauchy-Schwarz: s2^2 <= rest * q2
            if s2 * s2 > rest * q2: continue
            cur[i] = c; rec(i + 1, s2, q2)
        cur[i] = 0
    for S in sums: rec(0, S, tot)
    return out

def pairs_r1(L1, Lk, N):
    """count (Z1, Zk, c) with |Z1(y)| + |Zk(y - c)| <= 2 for all y (Zk's list holds both signs)."""
    cnt = 0; ex = None
    for z1 in L1:
        a1 = np.abs(z1)
        for zk in Lk:
            for c in range(N):
                if np.all(a1 + np.abs(np.roll(zk, c)) <= 2):
                    cnt += 1; ex = ex or (z1, np.roll(zk, c))
    return cnt, ex

if __name__ == '__main__':
    # name N p m lam r  (Q = Z_N; r = rank of K)
    import json
    rows = [l.split() for l in sys.argv[1:]]
    for name, N, p, m, lam, r, v in [(x[0], *map(int, x[1:])) for x in rows]:
        n = 4 * m * m; s = math.isqrt(n + lam * v); assert s * s == n + lam * v
        B = 2 ** r
        L1 = vec_list(N, p, B, m * m, lam * 2 ** (r - 1), [s // 2])
        Lk = vec_list(N, p, B if r > 1 else 2, m * m, 0, [m, -m])
        msg = f'{name} Q=Z{N} p={p} m={m} lam={lam} r={r}: |L1|={len(L1)} |Lk|={len(Lk)}'
        if r == 1 and L1 and Lk:
            c, ex = pairs_r1(L1, Lk, N); msg += f' compatible (Z1, Zk, shift) = {c}'
        print(msg, flush=True)
