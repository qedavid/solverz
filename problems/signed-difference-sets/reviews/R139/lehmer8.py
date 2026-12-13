"""Proposition 9.12 (prop:lehmer): brute force over all 3^9 elements eps[0] + sum eps_i C_i for every
prime p = 1 mod 8 up to a bound, compared with the statement (a)-(e). Usage: python lehmer8.py <bound>"""
import sys, itertools, math
import numpy as np

BOUND = int(sys.argv[1]) if len(sys.argv) > 1 else 20000

def primes_upto(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return [int(x) for x in np.nonzero(s)[0]]

def primitive_root(p):
    fac = set(); m = p - 1; d = 2
    while d * d <= m:
        while m % d == 0: fac.add(d); m //= d
        d += 1
    if m > 1: fac.add(m)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac): return g

EPS = np.array(list(itertools.product((-1, 0, 1), repeat=8)), dtype=np.int64)   # 6561 x 8

def class_table(p, g):
    """T[m][i][j] = #{y in C_j : y + g^m in C_i}; cls[x] = class of x (x != 0)."""
    cls = np.full(p, -1, dtype=np.int64)
    x = 1
    for e in range(p - 1):
        cls[x] = e % 8; x = x * g % p
    T = np.zeros((8, 8, 8), dtype=np.int64)
    ys = np.arange(1, p)
    for m in range(8):
        c = pow(g, m, p)
        z = (ys + c) % p
        ok = z != 0
        np.add.at(T[m], (cls[z[ok]], cls[ys[ok]]), 1)
    return cls, T

def found_sets(p, g):
    f = (p - 1) // 8
    cls, T = class_table(p, g)
    out = set()
    # lam_m = eps^T T[m] eps + e0 (eps_m + eps_{m+4f})
    quad = np.stack([np.einsum('ni,ij,nj->n', EPS, T[m], EPS) for m in range(8)], axis=1)   # 6561 x 8
    for e0 in (-1, 0, 1):
        lam = quad + e0 * (EPS + np.roll(EPS, -(4 * f) % 8, axis=1))
        good = np.nonzero((lam == lam[:, :1]).all(axis=1))[0]
        for n in good:
            eps = tuple(int(v) for v in EPS[n])
            k = f * sum(1 for v in eps if v) + (1 if e0 else 0)
            out.add(((e0,) + eps, k, int(lam[n, 0])))
    return out

UNITS = (1, 3, 5, 7)
def orbit(d):
    e0, eps = d[0], d[1:]
    res = set()
    for s in (1, -1):
        for r in UNITS:
            for j in range(8):
                new = [0] * 8
                for i in range(8):
                    new[(r * i + j) % 8] = s * eps[i]
                res.add((s * e0,) + tuple(new))
    return res

def vec(e0=0, **kw):
    v = [0] * 8
    for key, val in kw.items(): v[int(key[1:])] = val
    return (e0,) + tuple(v)
ALL1 = (1,) * 8
def excluded():
    ex = set()
    for d in [(0,) + (0,) * 8, (1,) + (0,) * 8, (1,) + ALL1, (0,) + ALL1, (-1,) + ALL1, (0, 1, -1, 1, -1, 1, -1, 1, -1)]:
        ex |= orbit(d)
    return ex
EXCL = excluded()

def is_sq(n):
    if n < 0: return False
    r = math.isqrt(n); return r * r == n
def has_b(p, B, C):
    """integer b with 18 b^2 + B b + C = p"""
    disc = B * B - 72 * (C - p)
    if disc < 0 or not is_sq(disc): return False
    r = math.isqrt(disc)
    return any((-B + s * r) % 36 == 0 for s in (1, -1))

def predicted(p):
    """The elements the proposition lists for p, with parameters where it states them."""
    f = (p - 1) // 8
    forms = []
    C0 = vec(c0=1)
    if (p - 9) % 64 == 0 and is_sq((p - 9) // 64) and (p - 1) % 8 == 0 and is_sq((p - 1) // 8):
        forms += [(C0, None), ((1,) + (0, 1, 1, 1, 1, 1, 1, 1), None), ((1,) + (-1, 1, 1, 1, 1, 1, 1, 1), None)]
    if p >= 441 and (p - 441) % 64 == 0 and is_sq((p - 441) // 64) and (p - 49) % 8 == 0 and is_sq((p - 49) // 8):
        forms += [((1,) + C0[1:], None), ((0,) + (0, 1, 1, 1, 1, 1, 1, 1), None), ((-1,) + (-1, 1, 1, 1, 1, 1, 1, 1), None)]
    if p >= 25 and (p - 25) % 64 == 0 and is_sq((p - 25) // 64) and has_b(p, 8, 1):
        forms += [(vec(c0=1, c1=-1, c3=-1), (3 * (p - 1) // 8, (p - 25) // 64))]
    if p >= 1225 and (p - 1225) % 64 == 0 and is_sq((p - 1225) // 64) and has_b(p, -56, 49):
        forms += [(vec(-1, c0=1, c1=-1, c3=-1), ((3 * p + 5) // 8, (p - 9) // 64))]
    if p == 73:
        forms += [(vec(c0=1, c1=1, c2=-1, c4=1), (36, 4)), (vec(-1, c0=1, c1=1, c2=1, c3=-1, c4=-1, c5=1, c7=-1), (64, 0))]
    if p == 89:
        forms += [(vec(c0=1, c1=1, c3=-1), (33, 1))]
    if p == 4201:
        forms += [(vec(c0=1, c1=1, c2=1, c3=-1, c5=-1), (2625, 65))]
    return forms

bad = 0; hits = []
for p in primes_upto(BOUND):
    if p % 8 != 1: continue
    g = primitive_root(p)
    found = found_sets(p, g)
    fd = {d: (k, lam) for d, k, lam in found}
    nontrivial = {d for d in fd if d not in EXCL}
    forms = predicted(p)
    pred = set()
    for d, par in forms:
        pred |= orbit(d)
    # "g replaced by another primitive root" multiplies the class indices by a unit r mod 8. This is NOT a
    # symmetry of the group (only D -> -D and the shifts i -> i+j are), so we test two things:
    #   necessity: every found set lies in the orbit (sign, shift, r) of a listed form;
    #   sufficiency: for each listed form, the set R of units r for which the r-multiplied form is a found set.
    pred_nontrivial = {d for d in pred if d not in EXCL}
    if not nontrivial <= pred_nontrivial:
        bad += 1
        print(f"MISMATCH p={p}: found but not listed: {len(nontrivial - pred_nontrivial)}")
        for d in sorted(nontrivial - pred_nontrivial)[:6]: print("   found only:", d, fd[d])
    for d, par in forms:
        works = []
        for r in UNITS:
            new_ = [0] * 8
            for i in range(8): new_[(r * i) % 8] = d[1 + i]
            dr = (d[0],) + tuple(new_)
            if dr in fd:
                works.append(r)
                if par is not None and fd[dr] != par:
                    bad += 1; print(f"PARAMETER MISMATCH p={p} {d}: stated {par}, computed {fd[dr]}")
        if not works:
            bad += 1; print(f"MISMATCH p={p}: listed form {d} is a signed difference set for no primitive root")
        print(f"   p={p} g={g}: listed form {d} params {par}: a signed difference set with classes of g^r for r in {works}")
    if nontrivial:
        hits.append(p)
        def small_orbit(d):   # sign and shifts only
            res = set()
            for sg in (1, -1):
                for j in range(8):
                    res.add((sg * d[0],) + tuple(sg * d[1 + (i - j) % 8] for i in range(8)))
            return res
        reps = sorted({min(small_orbit(d)) for d in nontrivial})
        print(f"p={p} (p mod 16 = {p % 16}, 2 a 4th power: {pow(2, (p - 1) // 4, p) == 1}): {len(reps)} set(s) up to sign and shift: " +
              "; ".join(f"{r_} k,lam={fd[r_]}" for r_ in reps))
    # sanity: the excluded elements that are signed difference sets
print(f"primes p = 1 mod 8 up to {BOUND} with a set outside the excluded list: {hits}")
print("mismatches with Proposition 9.12:", bad)
