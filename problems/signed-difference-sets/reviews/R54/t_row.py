# t_row.py: xrow.decide against brute force over all of {0,+-1}^G (small groups): counts of D with sum(D) = s >= 0.
# Three modes: all subgroup tests (the decision mode, without translation normal form), integrality only (control for
# the soundness of the subgroup tests), and the normalised mode (existence must agree).
import sys, math, itertools, collections, time
import numpy as np
import xrow
def brute(inv):
    v = math.prod(inv); els = list(itertools.product(*[range(a) for a in inv])); idx = {e: i for i, e in enumerate(els)}
    perms = [np.array([idx[tuple((x + y) % m for x, y, m in zip(e, g, inv))] for e in els]) for g in els]
    cnt = collections.Counter()
    total = 3 ** v; chunk = 200000
    pw = 3 ** np.arange(v, dtype=np.int64)
    for start in range(0, total, chunk):
        ids = np.arange(start, min(total, start + chunk), dtype=np.int64)
        D = (ids[:, None] // pw[None, :]) % 3 - 1
        lam = (D[:, perms[1]] * D).sum(1)
        ok = np.ones(len(ids), dtype=bool)
        for g in range(2, v):
            ok &= (D[:, perms[g]] * D).sum(1) == lam
            if not ok.any(): break
        for i in np.nonzero(ok)[0]:
            ks = int(np.abs(D[i]).sum()); sm = int(D[i].sum())
            if ks and sm >= 0: cnt[(ks, int(lam[i]))] += 1
    return cnt
ENGINE = 'python' if '--python' in sys.argv else 'rust'
groups = [[int(x) for x in a.split(',')] for a in sys.argv[1:] if not a.startswith('--')]
bad = 0; tot_sets = 0; npar = 0
PR = [0, 0]          # pruning calls, rows closed by pruning alone
for inv in groups:
    v = math.prod(inv); t0 = time.time()
    B = brute(inv)
    for k in range(1, v + 1):
        for lam in range(-k, k + 1):
            n = k - lam; s2 = n + lam * v
            if s2 < 0 or math.isqrt(s2) ** 2 != s2: continue
            if n == 0: continue          # degenerate (D = +-G), not in the table
            want = B.get((k, lam), 0)
            r1 = xrow.decide(inv, k, lam, 600, normalise=False, tests=True, count_all=True, engine=ENGINE)
            r2 = xrow.decide(inv, k, lam, 600, normalise=False, tests=False, count_all=True, engine=ENGINE)
            r3 = xrow.decide(inv, k, lam, 600, normalise=True, tests=True, count_all=False, engine=ENGINE)
            c1 = r1.get('count', 0) if r1['status'] != 'cut' else -1
            c2 = r2.get('count', 0) if r2['status'] != 'cut' else -1
            ex3 = r3['status'] == 'set'
            ex4 = True
            if ENGINE == 'rust':
                r4 = xrow.decide(inv, k, lam, 600, normalise=True, tests=True, count_all=False, engine=ENGINE, prune=True, reorder=True)
                ex4 = (r4['status'] == 'set') == (want > 0) and r4['status'] != 'cut'
                r5 = xrow.decide(inv, k, lam, 600, normalise=True, tests=True, count_all=False, engine=ENGINE, prune=True, reorder=False)
                ex4 = ex4 and (r5['status'] == 'set') == (want > 0) and r5['status'] != 'cut'
                PR[0] += r4.get('prune_calls', 0) + r5.get('prune_calls', 0); PR[1] += ('pruning' in r4.get('reason', '')) + ('pruning' in r5.get('reason', ''))
            npar += 1; tot_sets += want
            good = c1 == want and c2 == want and ex3 == (want > 0) and ex4
            if not good: bad += 1; print('DIFF', inv, k, lam, 'brute', want, 'tests', c1, 'integrality only', c2, 'normalised', r3['status'], flush=True)
    print(inv, 'done', round(time.time() - t0, 1), 's; parameter sets so far', npar, 'sets', tot_sets, 'bad', bad, 'prune calls', PR[0], 'closed by pruning', PR[1], flush=True)
