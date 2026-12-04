"""Which rows of the whole table meet C80's hypotheses for U = the largest 2-group quotient of exponent | 2-part(q+1)
(capped at |U| <= 16) and r | v, r = 3 mod 4, ord_r q = (r-1)/2 odd? Print status counts; exists rows are controls."""
import sys; sys.path.insert(0, '.')
from common import *
def shapes(v, k, l, ms):
    n = k - l; q = math.isqrt(n) if n > 0 else 0
    if q < 3 or q * q != n or not isprime(q): return []
    s0 = math.isqrt(k + l * (v - 1))
    if s0 * s0 != k + l * (v - 1): return []
    t2 = 1
    while (q + 1) % (2 * t2) == 0: t2 *= 2
    U = []
    for m in ms:
        a = 1
        while m % (2 * a) == 0: a *= 2
        if min(a, t2) > 1: U.append(min(a, t2))
    U = sorted(U)
    while math.prod(U) > 16: U = U[1:] if U[0] == 2 else [U[0] // 2] + U[1:]
    out = []
    N = math.prod(U)
    if N < 2: return []
    for r in factor(v):
        if r == 2 or r == q or r % 4 != 3: continue
        e = order(q, r)
        if e != (r - 1) // 2 or e % 2 == 0: continue
        if any(((sg * s0 - ep * q) % N == 0 and ((sg * s0 - ep * q) // N) % r == 0) for sg in (1, -1) for ep in (1, -1)): continue
        out.append((U, r, q, s0))
    return out
if __name__ == '__main__':
    R = rows(); hits = {}
    for i, r in R.items():
        v, k, l, ms = parse(r['key'])
        sh = shapes(v, k, l, ms)
        if sh: hits.setdefault(r['status'], []).append((i, sh))
    for st, x in hits.items(): print(st, len(x), [i for i, _ in x][:60])
