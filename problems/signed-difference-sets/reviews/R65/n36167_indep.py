"""H93: independent check for N36167. Is there a (121,40,13) difference set in Z_11^2 fixed by x -> 3x?
Method differs from F1's n36167.py: plain enumeration of ALL C(24,8) unions of nonzero 3-orbits (no pruning),
tested by character sums (|chi(A)|^2 = 27 for all nontrivial chi), then exact difference counts for any hit.
Also: all 3-invariant subsets of size 40 containing the origin are impossible (40 = 1 + 5m has no solution)."""
import itertools, numpy as np
q = 11
pts = [(a, b) for a in range(q) for b in range(q)]
orbs = []; seen = set()
for x in pts:
    if x == (0, 0) or x in seen: continue
    o = []; y = x
    while y not in seen: seen.add(y); o.append(y); y = (3 * y[0] % q, 3 * y[1] % q)
    orbs.append(o)
assert len(orbs) == 24 and all(len(o) == 5 for o in orbs)
# characters: one representative per 3-orbit of nonzero characters suffices (chi_{3c}(A) = chi_c(A^(3)) = chi_c(A)),
# but use all 120 nontrivial characters anyway (no reliance on that lemma).
w = np.exp(2j * np.pi / q)
M = np.array([[sum(w ** ((c[0] * x[0] + c[1] * x[1]) % q) for x in o) for o in orbs] for c in pts if c != (0, 0)])
combos = np.array(list(itertools.combinations(range(24), 8)), dtype=np.int8)
print('subsets', len(combos))
hits = []
for s in range(0, len(combos), 20000):
    C = combos[s:s + 20000]
    X = np.zeros((len(C), 24)); np.put_along_axis(X, C.astype(np.int64), 1.0, axis=1)
    vals = X @ M.T
    ok = np.all(np.abs(np.abs(vals) ** 2 - 27) < 1e-6, axis=1)
    hits += [tuple(c) for c in C[ok]]
print('3-invariant (121,40,13) DS in Z_11^2 (character test):', len(hits))
for h in hits[:3]:
    A = [x for i in h for x in orbs[i]]
    cnt = {}
    for x in A:
        for y in A:
            if x != y: d = ((x[0] - y[0]) % q, (x[1] - y[1]) % q); cnt[d] = cnt.get(d, 0) + 1
    print(h, sorted(set(cnt.values())), len(cnt))
# Sanity control: same code on Z_121 (cyclic) must find Singer sets.
v = 121; orbc = []; seen = set()
for x in range(1, v):
    if x in seen: continue
    o = []; y = x
    while y not in seen: seen.add(y); o.append(y); y = 3 * y % v
    orbc.append(o)
print('Z_121 orbit sizes', sorted(set(map(len, orbc))), len(orbc))
w = np.exp(2j * np.pi / v)
Mc = np.array([[sum(w ** (c * x % v) for x in o) for o in orbc] for c in range(1, v)])
L = len(orbc); sz = [len(o) for o in orbc]; found = 0
for r in range(0, L + 1):
    for C in itertools.combinations(range(L), r):
        if sum(sz[i] for i in C) != 40: continue
        val = Mc[:, list(C)].sum(axis=1)
        if np.all(np.abs(np.abs(val) ** 2 - 27) < 1e-6): found += 1
print('control: 3-invariant (121,40,13) DS in Z_121 avoiding 0:', found)
