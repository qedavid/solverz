"""Angle 3 check on V = Z19, p = 5, m = 5: orbits, L0 (orbit-constant, box |U|/2), zeros, P (min |beta|^2)."""
import itertools, numpy as np, csv, json, math
q, p, m = 19, 5, 5
orb = [];seen = set()
for x in range(q):
    if x in seen: continue
    o = []; y = x
    while y not in seen: seen.add(y); o.append(y); y = y * p % q
    orb.append(sorted(o))
print('orbits sizes', [len(o) for o in orb])
QR = sorted({x * x % q for x in range(1, q)})
print('orbit 1 is QR:', any(o == QR for o in orb))
def flat(Y, peak, off):
    F = np.fft.fft(Y); ac = np.rint(np.real(np.fft.ifft(F * np.conj(F)))).astype(int)
    return ac[0] == peak and all(ac[1:] == off)
def L0(s2, mu, box):
    out = []
    rng = range(-box, box + 1)
    for vals in itertools.product(rng, repeat=len(orb)):
        Y = np.zeros(q, dtype=int)
        for o, v in zip(orb, vals): Y[o] = v
        if Y.sum() == s2 and flat(Y, m * m + mu, mu): out.append(Y)
    return out
rows = {}
with open('../../../instances.csv', newline='', encoding='utf-8') as f:
    for r in csv.reader(f): rows[r[0]] = r
ids = ['N5434','N5435','N5452','N5453'] + ['N%d' % i for b in (24763,24783,24813,24838) for i in range(b, b + 4)]
for i in ids:
    key = rows[i][1]; st = rows[i][3]
    v, k, lam = [int(x) for x in key[4:key.index(',[')].split(',')]
    grp = json.loads(key[key.index('['):-1])
    U = sorted([g & -g for g in grp if g & -g > 1]); oU = math.prod(U)
    s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1)
    mu = lam * oU // 4; assert (lam * oU) % 4 == 0
    L = L0(s // 2, mu, oU // 2)
    zeros = [int((Y == 0).sum()) for Y in L]
    print(i, st, (v, k, lam), 'U', U, 's', s, 'mu', mu, '|L0|', len(L), [tuple(int(Y[o[0]]) for o in orb) for o in [0] for Y in L], 'zeros', zeros)
# P: min |beta|^2, beta in 2Z[i], beta = S mod 9, |S|^2 = 4 m^2
S = [(a, b) for a in range(-10, 11) for b in range(-10, 11) if a * a + b * b == 100]
P = {}
for (a, b) in S:
    best = min((x * x + y * y) for x in range(-30, 31, 2) for y in range(-30, 31, 2) if (x - a) % 9 == 0 and (y - b) % 9 == 0)
    P[(a, b)] = best
print('P by S', sorted(set(P.values())), 'min', min(P.values()))
# Order-4/8 coordinate test: even coords in [-4,4] congruent to S mod 9
ok = [(a, b) for (a, b) in S if any((x - a) % 9 == 0 and (y - b) % 9 == 0 for x in range(-4, 5, 2) for y in range(-4, 5, 2))]
print('S admitting a value with even coords in [-4,4]:', ok)
