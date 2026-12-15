import sys, math
from zp import *
def factor(n):
    out = []; d = 2
    while d * d <= n:
        if n % d == 0: out.append(d)
        while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out
cases = [tuple(map(int, a.split(','))) for a in sys.argv[1:]]
for p, r, n1 in cases:
    T = tgroup(p, r, factor(n1)); sc = selfconj(p, r)
    n = n1 if sc else p * p * n1; box = 1 if sc else p
    res = channels(p, r, n, T, box)
    if res is None: print((p, r, n1), 'T trivial'); continue
    found, leaves, capped = res
    u0 = next(u for u in T if len(powers(u, r)) == len(T))
    fix = [x for x in range(r) if (u0 - 1) * x % r == 0]
    print((p, r, n1), 'sc' if sc else 'nsc', '|T|', len(T), 'fix', len(fix), 'gcd(|T|,|fix|)', math.gcd(len(T), len(fix)),
          'leaves', leaves, 'capped' if capped else '', 'channels(centre 0)', len(found), flush=True)
