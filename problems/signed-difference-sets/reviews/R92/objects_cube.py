# Controls for the cube rule on real sets: every stored object (objects/O*.txt) whose n = p*m^2 meets the
# hypotheses and whose group has 3-rank >= 1, plus the Paley sets of GF(27) and GF(243).
# For each: image F on G/3G = Z_3^r, check flatness, F^3 = s[0] (mod 3), B2 exactly, mu_g, rule r <= 2w+1, (ii).
import os, glob, itertools, math, re, sys
import numpy as np
sys.path.insert(0, 'scratch/refuter/lfam')
from table_cube import factor, v3, reps
w0 = np.exp(2j * np.pi / 3)
def hyp(n):
    if n <= 0 or n % 3 == 0: return None
    f = factor(n); ones = [q for q in f if q % 3 == 1]
    if len(ones) != 1 or f[ones[0]] != 1: return None
    if any(e % 2 for q, e in f.items() if q % 3 == 2): return None
    p = ones[0]; return p, math.isqrt(n // p)
def check(name, Fimg, r, n):
    p, m = hyp(n)
    s = int(Fimg.sum())
    X = np.fft.fftn(Fimg.astype(float))  # X[chi] = sum_g F(g) e^{-2 pi i chi.g/3}: a character sum
    nz = [c for c in itertools.product(range(3), repeat=r) if any(c)]
    flat = all(abs(abs(X[c]) ** 2 - n) < 1e-6 for c in nz)
    # convolution cube, exact via integer arithmetic on the FFT result rounded
    C = np.real(np.fft.ifftn(X ** 3)); Ci = np.rint(C).astype(np.int64); assert np.abs(C - Ci).max() < 1e-6
    frob = all((Ci[g] - (s if not any(g) else 0)) % 3 == 0 for g in itertools.product(range(3), repeat=r))
    a, b = next((a, b) for a, b in reps(p) if a > 0 and b > 0)
    w = v3(a * b * (a - b)); pi3 = (a + b * w0) ** 3
    A = 2 * a - b; P = A ** 3 - 3 * p * A; Q = 3 * a * b * (a - b)
    # types: chi(F)^3 = eps m^3 pi^3 or eps m^3 conj(pi)^3 ; X here uses e^{-...}, i.e. X[c] = conj-char sum; fine for T
    eps = None; T = []
    for c in nz:
        z = X[c] ** 3
        hit = [(e, t) for e in (1, -1) for t in (0, 1) if abs(z - e * m ** 3 * (pi3 if t == 0 else np.conj(pi3))) < 1e-6]
        assert len(hit) == 1, (name, c, z)
        e, t = hit[0]
        if eps is None: eps = e
        assert e == eps, (name, 'two signs')
        if t == 0: T.append(c)
    one_of_pair = all(((tuple((-x) % 3 for x in c) in T) != (c in T)) for c in nz)
    mus = []; B2 = True
    for g in itertools.product(range(3), repeat=r):
        if not any(g): continue
        S = sum(w0 ** (sum(x * y for x, y in zip(c, g)) % 3) for c in T)  # with X = conj-char convention
        mu = S.imag / (math.sqrt(3) / 2); mui = round(mu); assert abs(mu - mui) < 1e-6 and abs(S.real + 0.5) < 1e-6
        mus.append(mui)
        lhs = 2 * 3 ** r * Ci[g]
        if lhs != 2 * s ** 3 - eps * m ** 3 * (P + 3 * Q * mui): B2 = False
    rule = r <= 2 * w + 1
    ii = (2 * s ** 3 - eps * m ** 3 * P) % 3 ** (r + 1) == 0
    print(f"{name}: r={r} n={n} p={p} m={m} w={w} s={s} flat={flat} frob={frob} eps-unique=True T-one-of-pair={one_of_pair} "
          f"B2={B2} |mu| set={sorted(set(abs(x) for x in mus))} sum mu^2 ok={sum(x*x for x in mus) == 3**(r-1)*(3**r-1)} rule={rule} (ii)={ii}")
def image(D, inv):
    idx3 = [i for i, d in enumerate(inv) if d % 3 == 0]; r = len(idx3)
    F = np.zeros((3,) * r, dtype=np.int64)
    for coords, sg in D: F[tuple(coords[i] % 3 for i in idx3)] += sg
    return F, r
cnt = 0
for fn in sorted(glob.glob('objects/O*.txt'), key=lambda x: int(re.findall(r'\d+', x)[-1])):
    lines = open(fn).read().split('\n')
    hd = re.match(r"(\S+) \((\d+), ?(\d+), ?(-?\d+)\)", lines[0])
    if not hd: continue
    inv = [int(x) for x in hd[1].replace('C', '').split('x')]; v, k, lam = int(hd[2]), int(hd[3]), int(hd[4])
    n = k - lam
    if hyp(n) is None or not any(d % 3 == 0 for d in inv): continue
    D = []
    for l in lines[1:]:
        t = l.split()
        if not t: continue
        D.append(([int(x) for x in t[:-1]], 1 if t[-1] == '+' else -1))
    F, r = image(D, inv); cnt += 1
    check(os.path.basename(fn) + f" {hd[1]} ({v},{k},{lam})", F, r, n)
print('objects meeting hypotheses with 3-rank >= 1:', cnt)
# Paley sets
def gf(q_exp, poly):  # poly: coefficients c0..c_{e-1} of x^e = -(c0 + c1 x + ...) mod 3 -> elements as tuples
    e = q_exp
    def mul(u, w):
        prod = [0] * (2 * e - 1)
        for i, a in enumerate(u):
            for j, b in enumerate(w): prod[i + j] = (prod[i + j] + a * b) % 3
        for d in range(2 * e - 2, e - 1, -1):
            c = prod[d]; prod[d] = 0
            if c:
                for i, pc in enumerate(poly): prod[d - e + i] = (prod[d - e + i] - c * pc) % 3
        return tuple(prod[:e])
    els = list(itertools.product(range(3), repeat=e))
    sq = {mul(x, x) for x in els if any(x)}
    return els, sq
for e, poly in ((3, (1, 2, 0)), (5, (1, 2, 0, 0, 0))):  # x^3 + 2x + 1, x^5 + 2x + 1
    els, sq = gf(e, poly)
    F = np.zeros((3,) * e, dtype=np.int64)
    for x in sq: F[x] = 1
    q = 3 ** e; k = len(sq); lam = (q - 3) // 4; n = k - lam
    check(f"Paley GF({q}) ({q},{k},{lam})", F, e, n)
    # images on Z_3^(e-1) quotient (sum over last coordinate): still flat with the same n
    check(f"Paley GF({q}) image on Z_3^{e-1}", F.sum(axis=-1), e - 1, n)
