"""Independent brute force of Angle B's 10 kills. For D fixed by x -> px on U x V, the contraction d of the
fixed fibre D_0 to E = U/Phi(U) = C2^r has entries in [-c, c], c = |U|/2^r; its Walsh values a_t = sum_e (-1)^(t.e) d_e
are the real channels X_t(0). Necessary: a_t = +-2m mod f (t != 0), a_0 = +-s mod f, f = gcd of the orbit sizes of
x -> px on V \ 0 (computed from the orbits); if 2 is self-conjugate mod exp V, sum(d) even. Count d meeting all."""
import itertools, math, sys
import numpy as np

ROWS = [  # id, v, k, lam, m, p, U, V(cyclic order)
    ("N7448", 176, 144, 108, 3, 3, [2, 2, 2, 2], 11), ("N24948", 304, 256, 156, 5, 5, [2, 2, 2, 2], 19),
    ("N24949", 304, 256, 156, 5, 5, [4, 2, 2], 19), ("N24950", 304, 256, 156, 5, 5, [8, 2], 19),
    ("N24951", 304, 256, 156, 5, 5, [4, 4], 19), ("N25003", 304, 286, 186, 5, 5, [2, 2, 2, 2], 19),
    ("N25004", 304, 286, 186, 5, 5, [4, 2, 2], 19), ("N25005", 304, 286, 186, 5, 5, [8, 2], 19),
    ("N25006", 304, 286, 186, 5, 5, [4, 4], 19), ("N69941", 496, 454, 258, 7, 7, [2, 2, 2, 2], 31),
    # passes expected (controls of the code's 'pass' side)
    ("N7449", 176, 144, 108, 3, 3, [4, 2, 2], 11), ("N69942", 496, 454, 258, 7, 7, [4, 2, 2], 31),
]

def orbit_gcd(q, p):
    seen, g = {0}, 0
    for x in range(1, q):
        if x in seen: continue
        y, sz = x, 0
        while y not in seen:
            seen.add(y); y = y * p % q; sz += 1
        g = math.gcd(g, sz)
    return g

def two_sc(q):
    return any(pow(2, j, q) == q - 1 for j in range(1, q))

def walsh_matrix(r):
    E = list(itertools.product((0, 1), repeat=r))
    return np.array([[(-1) ** sum(a * b for a, b in zip(t, e)) for e in E] for t in E], dtype=np.int64)

for rid, v, k, lam, m, p, U, q in ROWS:
    assert (k - lam) == 4 * m * m and v == math.prod(U) * q
    s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1)
    assert v - 2 * s + lam < m * m  # A2 domain
    r = len(U); oU = math.prod(U); c = oU >> r
    f = orbit_gcd(q, p); sc = two_sc(q)
    okv = lambda a, t: ((a - t) % f == 0) | ((a + t) % f == 0)
    W = walsh_matrix(r)
    nE = 1 << r
    count = 0
    if nE * math.log(2 * c + 1) < math.log(5e6):
        for d in itertools.product(range(-c, c + 1), repeat=nE):
            if sc and sum(d) % 2: continue
            a = W @ np.array(d)
            if okv(a[0], s) and all(okv(x, 2 * m) for x in a[1:]): count += 1
    else:  # r = 4, c = 1: split on the last coordinate of e
        assert r == 4 and c == 1
        W3 = walsh_matrix(3)
        half = np.array(list(itertools.product((-1, 0, 1), repeat=8)), dtype=np.int64)
        H = half @ W3.T              # Walsh on C2^3 of each half
        sums = half.sum(axis=1)
        vals = np.arange(-16, 17)
        good1 = np.array([okv(x, 2 * m) for x in vals]); good0 = np.array([okv(x, s) for x in vals])
        for i in range(len(half)):
            Pp = H[i] + H; Mm = H[i] - H   # t = (t', 0) and (t', 1); e3 = 0 half is 'lo'
            ok = good0[Pp[:, 0] + 16] & good1[Pp[:, 1:] + 16].all(axis=1) & good1[Mm + 16].all(axis=1)
            if sc: ok &= (sums[i] + sums) % 2 == 0
            count += int(ok.sum())
    print(rid, "U", U, "V", q, "p", p, "f", f, "2sc", sc, "solutions", count)
