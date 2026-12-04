"""On every object: SDS check; C9 fixed translate; C104/C105 bounds at every shift; C107 rule."""
import os, sys, glob, re, math
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from crit import c9mults, coords, index, forced_counts, isqrt_exact, ROOT
stats = dict(objs=0, sds_bad=0, c9_applies=0, c9_fail=0, c104_bad=0, c105_bad=0, c107_applies=0, c107_bad=0, tight104=0)
for f in sorted(glob.glob(os.path.join(ROOT, 'objects', 'O*.txt'))):
    lines = open(f, encoding='utf-8').read().split('\n')
    h = lines[0].split()
    ms = [int(x) for x in h[0].replace('C', '').split('x')]
    v, k, lam = [int(x) for x in h[1].strip('()').split(',')]
    assert int(np.prod(ms)) == v
    D = np.zeros(v, dtype=np.int64)
    for ln in lines[1:]:
        if not ln.strip(): continue
        p = ln.split()
        c = np.array([[int(x)] for x in p[:-1]])
        D[index(ms, c)[0]] = 1 if p[-1] == '+' else -1
    stats['objs'] += 1
    A = np.rint(np.fft.ifftn(np.abs(np.fft.fftn(D.reshape(ms))) ** 2).real).astype(np.int64).ravel()
    if np.count_nonzero(D) != k or A[0] != k or (v > 1 and not np.all(A[1:] == lam)):
        stats['sds_bad'] += 1; print('not SDS', f); continue
    n = k - lam; s = int(D.sum())
    if k == v - 1 and n > 0 and n % 4 == 1:
        stats['c107_applies'] += 1
        m = isqrt_exact(n)
        if not (s == 0 or (m is not None and s % m == 0)): stats['c107_bad'] += 1; print('C107 fails', f, v, k, lam, s)
    if n <= 0 or math.gcd(v, n) != 1 or v > 3000: continue
    T, e = c9mults(ms, n)
    stats['c9_applies'] += 1
    C = coords(ms)
    perms = [index(ms, t * C) for t in T]
    # find translate a with D(t x + a) = D(x + a)
    ok_a = None
    for a in range(v):
        ca = C[:, a:a + 1]
        Da = D[index(ms, C + ca)]
        if all(np.array_equal(Da[pm], Da) for pm in perms):
            ok_a = a; break
    if ok_a is None:
        stats['c9_fail'] += 1; print('C9: no fixed translate', f, ms, (v, k, lam), T[:6]); continue
    free = v - forced_counts(ms, T)
    fmin = int(free[1:].min())
    if 4 * fmin < 2 * n: stats['c104_bad'] += 1; print('C104 violated', f)
    if 4 * fmin == 2 * n: stats['tight104'] += 1
    if fmin + 3 * (k - abs(s)) < 2 * n: stats['c105_bad'] += 1; print('C105 violated', f)
print(stats)
