"""Independent octic tools (refuter): class array, cyclotomic numbers, all 3^9 sign patterns, canonical classes,
theorem's prediction. Written without reading the target's lambda code paths (formula re-derived, validated by
brute-force correlation in selftest())."""
import itertools, math, random
import numpy as np

def factor(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out

def is_prime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True

def prim_root(p, rng=None):
    fac = factor(p - 1)
    cands = range(2, p) if rng is None else (rng.randrange(2, p) for _ in iter(int, 1))
    return next(g for g in cands if all(pow(g, (p - 1) // r, p) != 1 for r in fac))

def classes(p, g):
    """cls[z] = ind_g(z) mod 8 for z != 0, cls[0] = 8. Built by pow(z, f) matched to zeta^k (no log table)."""
    f = (p - 1) // 8
    zeta = pow(g, f, p)
    roots = {pow(zeta, k, p): k for k in range(8)}
    z = np.arange(p, dtype=np.int64)
    r = np.ones(p, dtype=np.int64); b = z.copy(); e = f
    while e:
        if e & 1: r = r * b % p
        b = b * b % p; e >>= 1
    cls = np.full(p, 8, dtype=np.int64)
    for val, k in roots.items():
        cls[r == val] = k
    cls[0] = 8
    assert np.all(cls[1:] < 8)
    return cls

def cyclo(cls):
    p = len(cls)
    i = cls[1:p-1]; j = cls[2:p]          # z = 1..p-2, z+1 = 2..p-1
    return np.bincount(i * 8 + j, minlength=64).reshape(8, 8)

PATS = np.array([e for e in itertools.product((-1, 0, 1), repeat=9) if any(e)], dtype=np.int64)

def lambdas(cyc, f):
    """lam[m, n] = coefficient of D D^(-1) at g^m for pattern n. Derivation: x in C_i, x-d in C_j, d in C_m;
    u = x/d in C_(i-m), u-1 in C_(j-m), so count = (j-m, i-m); plus x=0 / x=d terms."""
    h = 4 * (f % 2)
    E, Z = PATS[:, :8], PATS[:, 8]
    out = []
    for m in range(8):
        idx = (np.arange(8) - m) % 8
        M = cyc[np.ix_(idx, idx)].T     # M[i,j] = cyc[j-m, i-m]
        out.append(np.einsum('ni,ij,nj->n', E, M, E) + Z * (E[:, m] + E[:, (m + h) % 8]))
    return np.array(out)

SYM = "-0+"
def s(e): return "".join(SYM[v + 1] for v in e[:8]) + "|" + SYM[e[8] + 1]
def parse(st): return tuple(SYM.index(c) - 1 for c in st.replace("|", ""))

def canon(e):
    best = None
    for k in (1, 3, 5, 7):
        for sh in range(8):
            t = tuple(e[(k * i + sh) % 8] for i in range(8)) + (e[8],)
            for u in (t, tuple(-v for v in t)):
                st = s(u)
                if best is None or st < best: best = st
    return best

TRIV = {canon(parse(x)) for x in ["00000000|+", "++++++++|0", "++++++++|+", "++++++++|-", "+-+-+-+-|0"]}

def hits(p, g=None):
    g = g or prim_root(p)
    cls = classes(p, g)
    cyc = cyclo(cls)
    lam = lambdas(cyc, (p - 1) // 8)
    ok = np.all(lam == lam[0], axis=0)
    out = {}
    for n in np.nonzero(ok)[0]:
        c = canon(tuple(PATS[n]))
        if c not in TRIV:
            out[c] = int(lam[0, n])
    return out, cyc, cls, g

def sq(n): 
    if n < 0: return False
    r = math.isqrt(n); return r * r == n

def has_b(p, a2, a1, a0):   # p = a2 b^2 + a1 b + a0 for an integer b: discriminant test
    D = a1 * a1 - 4 * a2 * (a0 - p)
    if not sq(D): return False
    r = math.isqrt(D)
    return any((-a1 + sg * r) % (2 * a2) == 0 for sg in (1, -1))

def predicted(p):
    E = set()
    if sq((p - 9)) and False: pass
    if (p - 9) % 64 == 0 and sq((p - 9) // 64) and (p - 1) % 8 == 0 and sq((p - 1) // 8):
        E |= {canon(parse(x)) for x in ["+0000000|0", "0+++++++|+", "-+++++++|+"]}
    if (p - 441) >= 0 and (p - 441) % 64 == 0 and sq((p - 441) // 64) and (p - 49) % 8 == 0 and sq((p - 49) // 8):
        E |= {canon(parse(x)) for x in ["+0000000|+", "0+++++++|0", "-+++++++|-"]}
    if p >= 25 and (p - 25) % 64 == 0 and sq((p - 25) // 64) and has_b(p, 18, 8, 1):
        E.add(canon(parse("+-0-0000|0")))
    if p >= 1225 and (p - 1225) % 64 == 0 and sq((p - 1225) // 64) and has_b(p, 18, -56, 49):
        E.add(canon(parse("+-0-0000|-")))
    if p == 73: E |= {canon(parse("++-0+000|0")), canon(parse("+++--+0-|-"))}
    if p == 89: E.add(canon(parse("++0-0000|0")))
    if p == 4201: E.add(canon(parse("+++-0-00|0")))  # C0+C1+C2-C3-C5
    return E

def brute_corr(p, cls, e):
    D = np.array([e[8] if c == 8 else e[c] for c in cls], dtype=np.int64)
    return np.array([int(np.dot(D, np.roll(D, d))) for d in range(p)])  # sum_x D(x) D(x-d)

def selftest():
    rng = random.Random(1)
    for p in (17, 41, 73, 89, 97, 113, 137, 193, 601):
        g = prim_root(p); cls = classes(p, g); cyc = cyclo(cls); f = (p - 1) // 8
        # log-table check
        x = 1
        for k in range(p - 1):
            assert cls[x] == k % 8; x = x * g % p
        lam = lambdas(cyc, f)
        for _ in range(40):
            n = rng.randrange(len(PATS)); e = PATS[n]
            c = brute_corr(p, cls, e)
            for m in range(8):
                assert c[pow(g, m, p)] == lam[m, n], (p, n, m)
            for d in range(1, p):
                assert c[d] == lam[cls[d], n]
    print("selftest ok")

if __name__ == "__main__":
    selftest()
