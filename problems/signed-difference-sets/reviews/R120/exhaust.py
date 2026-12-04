"""All signed difference sets (n > 0, s >= 0 after sign flip) in small abelian groups, then run_test on each."""
import os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'boot.py')).read())
import itertools, math
import numpy as np
import thm, run
from dp import only_monomial
thm.monomial_only_brute = only_monomial
from collections import Counter

def enum(ms):
    v = int(np.prod(ms))
    idx = list(itertools.product(*(range(m) for m in ms)))
    pos = {x: i for i, x in enumerate(idx)}
    perms = [np.array([pos[tuple((a + b) % m for a, b, m in zip(y, x, ms))] for y in idx]) for x in idx[1:]]
    found = []
    lo = min(v, 11); hi = v - lo
    low = np.array(list(itertools.product((-1, 0, 1), repeat=lo)), dtype=np.int8)  # 3^lo rows
    for high in itertools.product((-1, 0, 1), repeat=hi):
        D = np.empty((len(low), v), dtype=np.int8)
        D[:, :lo] = low; D[:, lo:] = np.array(high, dtype=np.int8)
        k = np.abs(D).sum(1, dtype=np.int32)
        ok = k > 0
        lam = None
        for p in perms:
            ac = (D.astype(np.int16) * D[:, p]).sum(1, dtype=np.int32)
            if lam is None: lam = ac
            else: ok &= ac == lam
            if not ok.any(): break
        if not ok.any(): continue
        for r in np.nonzero(ok)[0]:
            row = D[r]
            if (row == 1).sum() < (row == -1).sum(): continue
            if (row == 1).sum() == (row == -1).sum() and tuple(row) < tuple(-row): continue
            if k[r] - lam[r] <= 0: continue
            found.append(row.astype(np.int64))
    return found

def groups(nmax):
    def parts(n):  # abelian groups as invariant factors via primary decomposition
        f = thm.factor(n); opts = []
        for p, a in f.items():
            def pp(a, mx):
                if a == 0: yield []; return
                for b in range(min(a, mx), 0, -1):
                    for rest in pp(a - b, b): yield [b] + rest
            opts.append([[p ** b for b in part] for part in pp(a, a)])
        for combo in itertools.product(*opts):
            yield [m for c in combo for m in c]
    for n in range(2, nmax + 1):
        for g in parts(n): yield sorted(g)

if __name__ == '__main__':
    nmax = int(sys.argv[1]); nmin = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    stats = Counter(); viol = []
    for ms in groups(nmax):
        if int(np.prod(ms)) < nmin: continue
        sets = enum(ms)
        print('group', ms, 'sets', len(sets), flush=True)
        for row in sets:
            S = thm.SDS(ms, row.reshape(ms))
            assert S.ok
            stats['sets'] += 1
            run.test_set(S, stats, viol, '%s:%s' % (ms, ''.join('+-0'[{1: 0, -1: 1, 0: 2}[int(x)]] for x in row)))
    print(dict(stats)); print('violations', len(viol))
    for v_ in viol[:40]: print(v_)
