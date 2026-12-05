# For one row: run qimg on every quotient type of G (as a subgroup type) of order in [qmin, qmax], cap T s each.
import sys, math, itertools
from qimg import params, search, factor, pparts, is_subgroup_type, row
i, qmin, qmax, T = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
only = [[int(t) for t in x.split(',')] for x in sys.argv[5:]]
key, v, k, l, g = row(i)
def types(q):  # invariant-factor lists of abelian groups of order q
    out = []
    def rec(rem, acc):
        if rem == 1: out.append(acc); return
        for m in range(2, rem + 1):
            if rem % m == 0 and (not acc or m % acc[-1] == 0) and (rem == m or (rem // m) % m == 0): rec(rem // m, acc + [m])
    rec(q, []); return out
cands = only or [t for q in range(qmin, qmax + 1) if v % q == 0 for t in types(q) if is_subgroup_type(t, g)]
for t in cands:
    _, P = params(i, t)
    r = search(t, tlimit=T, log=lambda *a: None, **P)
    print(i, key, t, r['result'], 'nodes=%d time=%.1f' % (r['nodes'], r['time']), flush=True)
