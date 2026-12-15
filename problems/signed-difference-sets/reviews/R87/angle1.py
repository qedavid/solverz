"""Independent check of Angle 1 (M1-M4) and of the Z2^3 joins on V = Z_q (q prime), rows of 2-rank >= 3.
Lists from scratch: multiplier group M = <2> cap <p> in (Z/q)^*, vectors constant on M-orbits about a centre
(C9/C10/C53); L1 also by brute force without any multiplier for m = 3 (validation). Join on a Z2^3 quotient:
Y_0 (centred at 0, sum s/2 > 0), seven real channels (all signs, all translates); tests: Klein parity, W integral,
optional box |W| <= |U|/8 and weight sum |W| <= k."""
import csv, re, math, sys, itertools, collections
import numpy as np
WT = sys.argv[1] if len(sys.argv) > 1 else None
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d, ]+)\]\)")
def autoc(Y):
    q = len(Y); return np.array([int(np.dot(Y, np.roll(Y, -t))) for t in range(q)])
def orbits(q, p):
    gen = lambda g: {pow(g, j, q) for j in range(q)}
    M = gen(2) & gen(p)
    seen = set(); orbs = []
    for x in range(1, q):
        if x in seen: continue
        o = sorted({x * t % q for t in M}); seen |= set(o); orbs.append(o)
    return M, orbs
def orbit_vectors(q, orbs, bound, total=None):
    out = []
    for coef in itertools.product(range(-bound, bound + 1), repeat=1 + len(orbs)):
        if total is not None and coef[0] + sum(c * len(o) for c, o in zip(coef[1:], orbs)) != total: continue
        Y = np.zeros(q, dtype=np.int64); Y[0] = coef[0]
        for c, o in zip(coef[1:], orbs): Y[o] = c
        out.append(Y)
    return out
def L1_list(q, p, m):
    M, orbs = orbit_vectors_cache(q, p)
    base = [Y for Y in orbit_vectors(q, orbs, m) if (autoc(Y) == np.array([m * m] + [0] * (q - 1))).all()]
    T = {}
    for Y in base:
        for c in range(q):
            Z = np.roll(Y, c); T[Z.tobytes()] = Z
    return base, list(T.values())
_oc = {}
def orbit_vectors_cache(q, p):
    if (q, p) not in _oc: _oc[(q, p)] = orbits(q, p)
    return _oc[(q, p)]
def L1_brute(q, m):
    """All integer vectors on Z_q with autocorrelation m^2 delta (no multiplier), by DFS on the norm."""
    out = []
    def rec(i, Y, rem):
        if i == q:
            if rem == 0:
                A = np.array(Y); 
                if (autoc(A)[1:] == 0).all(): out.append(A)
            return
        r = math.isqrt(rem)
        for a in range(-r, r + 1): rec(i + 1, Y + [a], rem - a * a)
    rec(0, [], m * m); return out
def L0_list(q, p, m, half_s, mu, box):
    M, orbs = orbit_vectors_cache(q, p)
    want = np.array([m * m + mu] + [mu] * (q - 1))
    return [Y for Y in orbit_vectors(q, orbs, box, total=half_s) if (autoc(Y) == want).all()]
def join222(Y0, T, box=None, k=None, maxsol=1):
    q = len(Y0); buckets = collections.defaultdict(list)
    for Y in T: buckets[(Y % 2).tobytes()].append(Y)
    classes = {key: np.frombuffer(key, dtype=np.int64) for key in buckets}
    y0 = Y0 % 2; sols = 0; tries = 0
    taus = list(range(1, 8)); E = list(range(8))
    sign = {(t, e): (-1) ** bin(t & e).count('1') for t in range(8) for e in range(8)}
    keys = list(classes)
    for c1, c2, c4 in itertools.product(keys, repeat=3):
        f = {1: (classes[c1] - y0) % 2, 2: (classes[c2] - y0) % 2, 4: (classes[c4] - y0) % 2}
        cls = {}
        ok = True
        for t in taus:
            fv = np.zeros(q, dtype=np.int64)
            for b in (1, 2, 4):
                if t & b: fv = (fv + f[b]) % 2
            key = ((y0 + fv) % 2).tobytes()
            if key not in buckets: ok = False; break
            cls[t] = key
        if not ok: continue
        for choice in itertools.product(*[buckets[cls[t]] for t in taus]):
            tries += 1
            Ys = {0: Y0}; Ys.update(dict(zip(taus, choice)))
            good = True; wsum = 0
            for e in E:
                S = sum(sign[(t, e)] * Ys[t] for t in range(8))
                if (S % 4).any(): good = False; break
                Wv = S // 4
                if box is not None and (np.abs(Wv) > box).any(): good = False; break
                wsum += int(np.abs(Wv).sum())
            if good and k is not None and wsum > k: good = False
            if good:
                sols += 1
                if sols >= maxsol: return sols, tries
    return sols, tries
def m4_predict(Y0, T):
    for L in T:
        if ((Y0 - L) % 2).any(): continue
        d = (Y0 - L) % 4
        if not d.any(): return 'j=0'
        for L2 in T:
            if not ((d - 2 * L2) % 4).any(): return 'j=1'
    return None
def m3_m4_hyp(Y0, T):
    C = {tuple(Y % 2) for Y in T}; y0 = tuple(Y0 % 2)
    add = lambda a, b: tuple((x + y) % 2 for x, y in zip(a, b))
    diffs = [add(c, y0) for c in C]  # a with y0 + a in C
    Ds = set(diffs); m3 = True
    for a, b in itertools.combinations([d for d in diffs if any(d)], 2):
        if add(a, b) in Ds: m3 = False; break
    byc = collections.defaultdict(set)
    for Y in T: byc[tuple(Y % 2)].add(tuple(Y))
    m4 = all(len(s) == 2 and {tuple(-x for x in next(iter(s)))} | {next(iter(s))} == s for s in byc.values())
    return m3, m4
if __name__ == '__main__':
    q = int(sys.argv[2]); mset = [int(x) for x in sys.argv[3].split(',')]
    for m in mset:
        if m == 3:
            p = 3
            base, T = L1_list(q, p, m); B = L1_brute(q, m)
            bset = {tuple(x) for x in B}; tset = {tuple(x) for x in T} | {tuple(-x) for x in T}
            print('q=%d m=%d: L1 orbit-form translates (with signs) %d, brute force (no multiplier) %d, equal: %s' % (q, m, len(tset), len(bset), bset == tset), flush=True)
    rows = []
    for r in csv.DictReader(open(WT + "/instances.csv", newline="", encoding="utf-8")):
        mt = KEY.match(r["key"]); v, k, lam = int(mt[1]), int(mt[2]), int(mt[3]); grp = [int(x) for x in mt[4].split(",")]
        two = [g & -g for g in grp]; odd = [g // t for g, t in zip(grp, two)]
        if sorted(o for o in odd if o > 1) != [q]: continue
        n = k - lam; m = math.isqrt(n // 4)
        if n % 4 or 4 * m * m != n or m not in mset: continue
        U = sorted(t for t in two if t > 1)
        if len(U) < 3: continue
        rows.append((r["id"], r["key"], r["status"], v, k, lam, U, m))
    for rid, key, st, v, k, lam, U, m in rows:
        pr = {3: 3, 5: 5, 9: 3, 7: 7}[m]
        nU = math.prod(U); t = n = None
        s = math.isqrt(4 * m * m + lam * v)
        if s * s != 4 * m * m + lam * v: print(rid, 'no s'); continue
        mu = lam * nU // 4
        L0 = L0_list(q, pr, m, s // 2, mu, nU // 2)
        base, T = L1_list(q, pr, m)
        Tall = {Y.tobytes(): Y for Y in T}
        for Y in T: Tall[(-Y).tobytes()] = -Y
        T = list(Tall.values())
        out = []
        for Y0 in L0:
            nb, tr = join222(Y0, T)
            wb, tr2 = join222(Y0, T, box=nU // 8, k=k)
            pred = m4_predict(Y0, T); m3, m4 = m3_m4_hyp(Y0, T)
            out.append('Y0=%s nobox:%s box+wt:%s M4:%s hyp(M3,M4)=%s,%s' % (list(Y0[[0, 1, 2]]), 'alive' if nb else 'DEAD', 'alive' if wb else 'DEAD', pred or 'dead', m3, m4))
        print(rid, key, st, 'U=%s |L0|=%d |T|=%d' % (U, len(L0), len(T)), '; '.join(out) if out else 'L0 empty', flush=True)
