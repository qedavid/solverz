"""Independent mirrors of the C104, C105, C107 criteria; run on all `exists` rows and on all objects."""
import csv, re, os, glob, math, sys
import numpy as np
ROOT = os.path.join(os.path.dirname(__file__), '..', '..', '..')

def primes_of(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out

def c9mults(ms, n):
    e = 1
    for m in ms: e = e * m // math.gcd(e, m)
    S = None
    for q in primes_of(n):
        pw, x = set(), 1 % e
        for _ in range(e + 1):
            pw.add(x); x = x * q % e
        S = pw if S is None else S & pw
    return sorted(t for t in S if math.gcd(t, e) == 1), e

def coords(ms):
    v = int(np.prod(ms))
    idx = np.arange(v)
    cs = []
    for m in reversed(ms):
        cs.append(idx % m); idx = idx // m
    return np.array(list(reversed(cs)))  # shape (len(ms), v), mixed radix, last fastest

def index(ms, C):
    out = np.zeros(C.shape[1], dtype=np.int64)
    for i, m in enumerate(ms):
        out = out * m + (C[i] % m)
    return out

def forced_counts(ms, T):
    """count[p] = #{x : exists t in T, t x = x + p}; free(p) = v - count[p]"""
    v = int(np.prod(ms)); C = coords(ms)
    ms_a = np.array(ms)[:, None]
    pairs = []
    for t in T:
        d = index(ms, (t - 1) * C)
        pairs.append(np.arange(v, dtype=np.int64) * v + d)
    u = np.unique(np.concatenate(pairs)) if pairs else np.array([], dtype=np.int64)
    return np.bincount(u % v, minlength=v)

def isqrt_exact(N):
    if N < 0: return None
    r = math.isqrt(N)
    return r if r * r == N else None

def onezero_kills(v, k, lam):
    n = k - lam
    if k != v - 1 or n <= 0 or n % 4 != 1: return False
    s = isqrt_exact(k + lam * (v - 1))
    if s is None or s == 0: return False
    m = isqrt_exact(n)
    return not (m is not None and s % m == 0)

def row_test(ms, k, lam, maxv=4000):
    v = int(np.prod(ms)); n = k - lam
    res = {'c107': onezero_kills(v, k, lam)}
    if n <= 0 or math.gcd(v, n) != 1 or v > maxv: return res
    T, e = c9mults(ms, n)
    cnt = forced_counts(ms, T)
    free = v - cnt
    fmin = int(free[1:].min())
    res['c104'] = 4 * fmin < 2 * n
    s = isqrt_exact(k + lam * (v - 1))
    if s is not None: res['c105'] = fmin + 3 * (k - s) < 2 * n
    res['fmin'] = fmin
    return res

if __name__ == '__main__':
    rows = list(csv.DictReader(open(os.path.join(ROOT, 'instances.csv'), encoding='utf-8')))
    which = sys.argv[1] if len(sys.argv) > 1 else 'exists'
    hits, tested = [], 0
    for r in rows:
        if r['status'] != which: continue
        m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', r['key'])
        ms = [int(x) for x in m[4].split(',')]
        res = row_test(ms, int(m[2]), int(m[3]))
        tested += 1
        if any(res.get(c) for c in ('c104', 'c105', 'c107')):
            hits.append((r['id'], r['key'], res))
    print(which, 'rows tested', tested, 'killed', len(hits))
    for h in hits[:50]: print(h)
