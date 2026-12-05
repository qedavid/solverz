"""H93: formulation-independent check of N4042 for one planar Z (all 36 are one unit orbit: n4042_indep.log).
No pruning: every M = {0} + 7 of the 40 orbits outside Z (C(40,7) = 18,643,560) is tested by the character criterion
|chi(Z) + 2 chi(M)|^2 = 77 for every nontrivial chi (D = G - Z - 2M). Validation: a planted target is found."""
import itertools, numpy as np, sys, time
v, t = 133, 11
orb = []; seen = set()
for x in range(v):
    if x in seen: continue
    o = []; y = x
    while y not in seen: seen.add(y); o.append(y); y = y * t % v
    orb.append(sorted(o))
R = len(orb)
w = np.exp(2j * np.pi * np.arange(v) / v)
# chi_c(orbit i) for c = 1..132 (all nontrivial characters, no reduction to classes)
X = np.array([[w[(c * np.array(o)) % v].sum() for o in orb] for c in range(1, v)])   # 132 x 45
def planar(Z):
    s = np.zeros(v, int)
    els = [x for i in Z for x in orb[i]]
    for a in els:
        for b in els:
            if a != b: s[(a - b) % v] += 1
    return (s[1:] == 1).all()
Z = next(c for c in itertools.combinations(range(1, R), 4) if planar(c))
cand = [i for i in range(1, R) if i not in Z]
base = X[:, list(Z)].sum(axis=1) + 2 * X[:, 0]          # chi(Z) + 2 chi(origin)
def scan(target_abs2, base):
    hits = []; combos = itertools.combinations(range(len(cand)), 7); Cc = X[:, cand] * 2
    while True:
        chunk = np.array(list(itertools.islice(combos, 50000)), dtype=np.int64)
        if len(chunk) == 0: break
        CT = Cc.T
        vals = np.repeat(base[None, :], len(chunk), axis=0)
        for j in range(7): vals += CT[chunk[:, j]]
        ok = np.all(np.abs(np.abs(vals) ** 2 - target_abs2[None, :]) < 1e-6, axis=1)
        hits += [tuple(cand[j] for j in r) for r in chunk[ok]]
    return hits
# validation: planted M0 -> its own |chi|^2 profile as target must be found
M0 = (cand[3], cand[8], cand[11], cand[20], cand[25], cand[31], cand[39])
prof = np.abs(base + 2 * X[:, list(M0)].sum(axis=1)) ** 2
t0 = time.time(); h = scan(prof, base); print('planted', M0, 'found' if M0 in h else 'MISSED', len(h), f'{time.time()-t0:.0f}s'); sys.stdout.flush()
t0 = time.time(); h = scan(np.full(v - 1, 77.0), base)
print('Z', Z, 'M candidates', 18643560, 'solutions', len(h), f'{time.time()-t0:.0f}s')
