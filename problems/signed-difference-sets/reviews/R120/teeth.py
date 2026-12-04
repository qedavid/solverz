"""Does the tester catch broken variants of Theorem A? Counts (set, t) where a variant fires on a non-multiplier."""
import os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'boot.py')).read())
import math, numpy as np
from collections import Counter
import thm, run
R = sys.argv[1]
items = run.load_objects(R + '/objects') + run.load_johnson(R + '/scratch/johnson/raw/data/sds-2026-11-v1.1/sets.json')
c = Counter(); ex = {}
for name, ms, D, info in items:
    S = thm.SDS(ms, D)
    if not S.ok or S.n <= 0: continue
    for t in thm.units(S.e):
        if t == 1: continue
        F = S.F(t).ravel(); nz = np.nonzero(F)[0]
        mult = len(nz) == 1 and F[nz[0]] == S.n
        M = S.Mt(t)
        Mall = 1
        for q, a in thm.factor(S.n).items(): Mall *= q ** max(0, a - thm.vq(S.v, q))
        Mnov = 1
        for q, a in thm.factor(S.n).items():
            if thm.good(q, t, S.e): Mnov *= q ** a
        mu = S.v - 2 * S.s + S.lam
        variants = {'a_nonstrict M>=beta': M >= S.beta, 'a_beta-2': M > S.beta - 2,
                    'all primes good': Mall > S.beta, 'no v-correction': Mnov > S.beta,
                    'beta=lam (Hall FMT)': M > S.lam, 'b_without_4': S.k == S.v and M > S.beta}
        for k_, f in variants.items():
            if f and not mult:
                c[k_] += 1; ex.setdefault(k_, (os.path.basename(str(name)), t, S.v, S.k, S.lam, M, S.beta))
print(dict(c))
for k_, x in ex.items(): print(k_, x)
