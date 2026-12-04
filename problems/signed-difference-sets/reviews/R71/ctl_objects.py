"""Check 3a: every known set (main + worktree objects/) with n = m^2, m >= 2: verify it is an SDS exactly, then for EVERY
self-conjugate e (all divisors of exp G, own test) compute the contraction W on G/eG and check
h W(x) = sum D mod m for all x, sum W^2 = n + lam c, |W| <= c; and that the count system (exact DP) is feasible.
Also the broken-hypothesis control: for e NOT self-conjugate, how often the congruence fails on real sets."""
import os, re, math, itertools, collections, sys
import numpy as np
from rlib import selfconj, primes, lcm_all, divisors, counts_feasible
ROOT = r'F:/WIN_DATA/Documents/Coding/solverz'
DIRS = [ROOT + '/problems/signed-difference-sets/objects', ROOT + '/.worktrees/signed-difference-sets/problems/signed-difference-sets/objects']
HDR = re.compile(r'((?:C\d+x)*C\d+)\s*\((\d+),(\d+),(-?\d+)\)')
def load(p):
    L = open(p, encoding='utf-8').read().split('\n')
    mm = HDR.match(L[0].strip())
    dims = tuple(int(x[1:]) for x in mm[1].split('x')); v, k, lam = int(mm[2]), int(mm[3]), int(mm[4])
    D = np.zeros(dims, dtype=np.int64)
    for line in L[1:]:
        a = line.split()
        if not a: continue
        D[tuple(int(x) for x in a[:-1])] = {'+': 1, '-': -1}[a[-1]]
    return dims, v, k, lam, D
def is_sds(D, k, lam):
    F = np.fft.fftn(D.astype(float)); A = np.rint(np.fft.ifftn(np.abs(F) ** 2).real).astype(np.int64).ravel()
    return int(np.abs(D).sum()) == k and A[0] == k and np.all(A[1:] == lam)
def contract(D, dims, e):
    q = tuple(math.gcd(a, e) for a in dims); W = np.zeros(q, dtype=np.int64)
    for idx in np.argwhere(D != 0):
        W[tuple(int(i) % qq for i, qq in zip(idx, q))] += D[tuple(idx)]
    return W, int(np.prod(q))
seen = set(); stats = collections.Counter(); fails = []
for d in DIRS:
    for f in sorted(os.listdir(d)):
        if not f.endswith('.txt'): continue
        dims, v, k, lam, D = load(os.path.join(d, f))
        key = (dims, k, lam, D.tobytes())
        if key in seen: continue
        seen.add(key); stats['sets'] += 1
        print('#', f, dims, k, lam, flush=True)
        if not is_sds(D, k, lam): stats['not an SDS'] += 1; fails.append(('notSDS', f)); continue
        n = k - lam; m = math.isqrt(n) if n > 0 else 0
        if m < 2 or m * m != n: continue
        stats['square n'] += 1; sig = int(D.sum()); ps = primes(m)
        for e in divisors(lcm_all(dims)):
            if e < 2: continue
            W, h = contract(D, dims, e); c = v // h
            if h < 2: continue
            sc = all(selfconj(p, e) for p in ps)
            cong = all((h * int(w) - sig) % m == 0 for w in W.ravel())
            mom = int(W.sum()) == sig and int((W * W).sum()) == n + lam * c and int(np.abs(W).max()) <= c
            if sc:
                stats['sc pairs'] += 1
                if m // math.gcd(h, m) > 1: stats['sc pairs, nonvacuous'] += 1
                if not (cong and mom): fails.append(('SC-FAIL', f, dims, k, lam, e)); stats['sc FAIL'] += 1
                A = [w for w in range(-c, c + 1) if (h * w - sig) % m == 0]
                if len(A) * h * h <= 4 * 10 ** 5:
                    ok = counts_feasible(A, h, sig, n + lam * c)[0]; stats['dp run'] += 1
                    if not ok: fails.append(('DP-KILLS-REAL-SET', f, e)); stats['dp false kill'] += 1
            else:
                stats['non-sc pairs'] += 1
                if not cong: stats['non-sc: congruence fails'] += 1
                if not mom: fails.append(('MOMENT-FAIL', f, e))
print(dict(stats), flush=True); print('fails', fails[:50], flush=True)
