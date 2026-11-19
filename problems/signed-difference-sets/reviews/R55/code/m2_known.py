"""O4: test M2 on every verified known set: for every n1 | n (full prime powers of primes not dividing v) with n1 > mu,
every t in the intersection of <p> mod exp G (p | n1) must satisfy D^(t) = D + g0 for some g0.
Also a control: t outside that group should often fail (teeth)."""
import math, itertools, numpy as np, collections
import known, s8_check as s8

def pw(p, e):
    S = set(); x = 1 % e
    while x not in S: S.add(x); x = x * p % e
    return S

def apply_t(arr, shape, t):
    out = np.zeros_like(arr)
    idx = np.indices(shape).reshape(len(shape), -1).T
    for x in idx:
        y = tuple((t * xi) % a for xi, a in zip(x, shape))
        out[y] = arr[tuple(x)]
    return out

def is_translate(A, B):
    """is B = A shifted by some g?"""
    shape = A.shape
    nz = np.argwhere(A != 0)
    x0 = tuple(nz[0])
    for y in np.argwhere(B == A[x0]):
        g = tuple((yi - xi) % a for yi, xi, a in zip(y, x0, shape))
        if np.array_equal(np.roll(A, g, axis=tuple(range(len(shape)))), B): return True
    return False

tests = collections.Counter(); fails = []; ctl = collections.Counter()
seen = set()
for name, shape, (v, k, lam), arr in known.all_known():
    key = (shape, arr.tobytes())
    if key in seen: continue
    seen.add(key)
    n = k - lam; s = math.isqrt(n + lam * v)
    if np.sum(arr) < 0: arr = -arr
    mu = lam + v - 2 * s
    e = math.lcm(*shape)
    ps = [p for p in s8.factor(n) if v % p]
    Mall = set()
    for mask in range(1, 2 ** len(ps)):
        sub = [p for i, p in enumerate(ps) if mask >> i & 1]
        n1 = math.prod(p ** s8.factor(n)[p] for p in sub)
        if n1 <= mu: continue
        M = None
        for p in sub: M = pw(p, e) if M is None else M & pw(p, e)
        Mall |= M
    if not Mall: continue
    for t in sorted(Mall):
        if t == 1: continue
        ok = is_translate(arr, apply_t(arr, shape, t))
        tests[('gcd>1' if math.gcd(v, n) > 1 else 'gcd=1', ok)] += 1
        if not ok: fails.append((name, shape, (v, k, lam), t))
    # control: units not in Mall
    for t in range(2, min(e, 40)):
        if math.gcd(t, e) == 1 and t % e not in Mall:
            ctl[is_translate(arr, apply_t(arr, shape, t))] += 1
print("M2 tests (kind, holds):", dict(tests)); print("failures:", fails[:10]); print("control units outside M' (holds?):", dict(ctl))
