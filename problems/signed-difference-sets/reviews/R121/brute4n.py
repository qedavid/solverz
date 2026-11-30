"""Exhaustive: every ternary f on every abelian group of order v <= VMAX; collect realized (k, lam); test
4ndrxxs' norm_cofactor_through_thirty (thm4n.hyp / paley) and our IsSDS semantics on small groups."""
import os, sys, itertools, collections
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
import site; sys.path.append(site.getusersitepackages())
import numpy as np
src = open(os.path.join(D, 'thm4n.py'), encoding='utf-8').read().split('KEY = ')[0]; ns = {'__file__': os.path.join(D, 'thm4n.py')}; exec(src, ns)
hyp, paley = ns['hyp'], ns['paley']
VMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
def groups(v):
    # invariant-factor lists m1 | m2 | ... with product v
    def rec(rem, first):
        if rem == 1: yield []; return
        for m in range(first if first > 1 else 2, rem + 1):
            if rem % m == 0:
                for rest in rec(rem // m, m):
                    if not rest or rest[0] % m == 0: yield [m] + rest
    return [g for g in rec(v, 2)]
viol = []; realized = collections.defaultdict(set)
VMIN = int(sys.argv[2]) if len(sys.argv) > 2 else 2
for v in range(VMIN, VMAX + 1):
    for ms in groups(v):
        els = list(itertools.product(*[range(m) for m in ms]))
        idx = {e: i for i, e in enumerate(els)}
        perm = np.array([[idx[tuple((a + b) % m for a, b, m in zip(x, t, ms))] for x in els] for t in els])  # perm[t][x] = x+t
        found = set(); B = 3 ** min(v, 10); rest = v - min(v, 10)
        low = np.array(list(itertools.product((-1, 0, 1), repeat=min(v, 10))), dtype=np.int8)
        for hi in itertools.product((-1, 0, 1), repeat=rest):
            F = np.concatenate([low, np.tile(np.array(hi, dtype=np.int8), (len(low), 1))], axis=1).astype(np.int32) if rest else low.astype(np.int32)
            C = np.stack([(F * F[:, perm[t]]).sum(1) for t in range(1, v)], axis=1)
            flat = (C == C[:, :1]).all(1)
            for i in np.nonzero(flat)[0]:
                found.add((int((F[i] != 0).sum()), int(C[i, 0])))
        for k, lam in found:
            realized[(v, tuple(ms))].add((k, lam))
            for p, s in hyp(v, k, lam):
                if not paley(v, k, lam, p, s): viol.append((v, ms, k, lam, p, s))
        # theorem's 'if' direction: Paley parameters must be realized
        for k in range(0, v + 1):
            for lam in range(-v, v + 1):
                for p, s in hyp(v, k, lam):
                    if paley(v, k, lam, p, s) and (k, lam) not in found: viol.append(('missing paley', v, ms, k, lam))
        print(v, ms, 'realized', len(found), 'hyp-rows realized:', sorted((k, l) for k, l in found if hyp(v, k, l)), flush=True)
print('VIOLATIONS', viol)
