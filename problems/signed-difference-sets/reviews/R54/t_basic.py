# basic self-tests of xeng: brute force over a coefficient box, and variants against each other
import sys, time, itertools
import xeng as X
def brute(M, n, B):
    R = X.Ring.get(M); out = set()
    for c in itertools.product(range(-B, B + 1), repeat=R.d):
        if any(c) and R.is_norm(list(c), n): out.add(c)
    return out
for M, n, B in [(1, 9, 3), (2, 4, 2), (3, 7, 4), (4, 25, 6), (5, 5, 3), (5, 11, 3), (7, 2, 2), (7, 4, 2), (7, 8, 3), (8, 2, 2), (8, 9, 3), (9, 3, 2), (9, 9, 3), (12, 4, 2), (12, 13, 4), (15, 4, 1), (16, 2, 1), (20, 5, 1), (24, 9, 1), (7, 14, 3), (15, 16, 1), (21, 7, 1)]:
    t0 = time.time()
    res = {}
    for name, kw in (('full', {}), ('noprimes', dict(use_primes=False)), ('nodescent', dict(descent=False)), ('raw', dict(descent=False, use_primes=False)), ('cap0', dict(close_cap=0))):
        st = X.Stats()
        res[name] = (set(X.full_list(M, n, st, **kw)), dict(st))
    S = res['full'][0]
    Bs = brute(M, n, B)
    inbox = {a for a in S if max(abs(x) for x in a) <= B}
    same = all(res[k][0] == S for k in res)
    print(M, n, len(S), 'brute', len(Bs), 'OK' if inbox == Bs else 'DIFF', 'variants', 'OK' if same else 'DIFF ' + str({k: len(v[0]) for k, v in res.items()}), round(time.time() - t0, 2), res['full'][1], flush=True)
