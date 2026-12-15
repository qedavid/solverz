"""Validate orbsearch (free mode, all solutions) against a numpy brute force on small groups."""
import math, itertools, numpy as np, sys
import drive
def brute(shape, k, lam, s):
    v = math.prod(shape)
    cnt = 0
    E = drive.elements(shape)
    # all vectors in {-1,0,1}^v with k nonzeros, sum s: enumerate supports then signs
    sh = tuple(shape)
    for supp in itertools.combinations(range(v), k):
        m = (k - s) // 2
        for neg in itertools.combinations(supp, m):
            arr = np.zeros(v, dtype=np.int64); arr[list(supp)] = 1; arr[list(neg)] = -1
            a = arr.reshape(sh)
            F = np.fft.fftn(a.astype(float)); ac = np.rint(np.fft.ifftn(F * np.conj(F)).real).reshape(-1)
            if ac[0] == k and np.all(ac[1:] == lam): cnt += 1
    return cnt
cases = []
for shape in [(5,), (6,), (7,), (8,), (2, 4), (9,), (3, 3), (10,), (11,), (12,), (2, 6), (13,)]:
    v = math.prod(shape)
    for k in range(1, v + 1):
        for lam in range(-k, k):
            n = k - lam
            if n < 1: continue
            s2 = n + lam * v
            if s2 < 0: continue
            s = math.isqrt(s2)
            if s * s != s2 or (k - s) % 2 or s > k: continue
            if math.comb(v, k) * math.comb(k, (k - s) // 2) > 300000: continue
            cases.append((shape, k, lam, s))
bad = 0; tot = 0
for shape, k, lam, s in cases:
    b = brute(shape, k, lam, s)
    res, _ = drive.run(list(shape), k, lam, [[i] for i in range(math.prod(shape))], cap=60, mode='all', tag='val')
    e = int(res.split('sols=')[1].split()[0])
    tot += 1
    if b != e: bad += 1; print("MISMATCH", shape, k, lam, b, res)
    elif b: print("ok", shape, k, lam, b)
print("cases", tot, "mismatches", bad)
