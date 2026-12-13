"""Independent re-run of the exhaustive search behind Proposition 9.11 (signed unions of cyclotomic classes of
order 8): for every prime p = 1 mod 8 up to a bound, find all D = eps[0] + sum_i eps_i C_i that are signed difference
sets, and compare with the cases (a)-(e) of the statement (after the trivial ones are removed)."""
import sys, itertools
import numpy as np

BOUND = int(sys.argv[1]) if len(sys.argv) > 1 else 100000

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

def prim_root(p):
    fac = [q for q in primes_upto(int(p ** 0.5) + 1) if (p - 1) % q == 0]
    m = p - 1
    for q in list(fac):
        while m % q == 0: m //= q
    if m > 1: fac.append(m)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac): return g

E = np.array(list(itertools.product((-1, 0, 1), repeat=8)), dtype=np.int64)  # 6561 x 8

def canon(e, eps):
    best = None
    for sgn in (1, -1):
        for r in (1, 3, 5, 7):
            for j in range(8):
                t = tuple(sgn * e[(r * i + j) % 8] for i in range(8)) + (sgn * eps,)
                if best is None or t < best: best = t
    return best

def pat(d, eps): return canon(tuple(d), eps)
TRIV = {pat((0,) * 8, 0), pat((0,) * 8, 1), pat((1,) * 8, 1), pat((1,) * 8, 0), pat((1,) * 8, -1),
        pat((1, -1) * 4, 0)}
A = [pat((1, 0, 0, 0, 0, 0, 0, 0), 0), pat((0, 1, 1, 1, 1, 1, 1, 1), 1), pat((-1, 1, 1, 1, 1, 1, 1, 1), 1)]
B = [pat((1, 0, 0, 0, 0, 0, 0, 0), 1), pat((0, 1, 1, 1, 1, 1, 1, 1), 0), pat((-1, 1, 1, 1, 1, 1, 1, 1), -1)]
Cc = pat((1, -1, 0, -1, 0, 0, 0, 0), 0)
Dd = pat((1, -1, 0, -1, 0, 0, 0, 0), -1)
E73 = {pat((1, 1, -1, 0, 1, 0, 0, 0), 0), pat((1, 1, 1, -1, -1, 1, 0, -1), -1)}
E89 = {pat((1, 1, 0, -1, 0, 0, 0, 0), 0)}
E4201 = {pat((1, 1, 1, -1, 0, -1, 0, 0), 0)}

def issq(x):
    if x < 0: return False
    r = int(round(x ** 0.5)); return any((r + d) ** 2 == x for d in (-1, 0, 1))

def rep(p, c0, a, b, c):
    """p = c0 + 64 w^2 and p = a b^2 + ... handled by caller"""
    return (p - c0) >= 0 and (p - c0) % 64 == 0 and issq((p - c0) // 64)

def expected(p):
    ex = set()
    if rep(p, 9, 0, 0, 0) and (p - 1) % 8 == 0 and issq((p - 1) // 8): ex |= set(A)
    if rep(p, 441, 0, 0, 0) and (p - 49) % 8 == 0 and issq((p - 49) // 8): ex |= set(B)
    if rep(p, 25, 0, 0, 0) and any(18 * b * b + 8 * b + 1 == p for b in range(-400, 401)): ex.add(Cc)
    if rep(p, 1225, 0, 0, 0) and any(18 * b * b - 56 * b + 49 == p for b in range(-400, 401)): ex.add(Dd)
    if p == 73: ex |= E73
    if p == 89: ex |= E89
    if p == 4201: ex |= E4201
    return ex

bad = 0; found_any = []
for p in primes_upto(BOUND):
    if p % 8 != 1: continue
    f = (p - 1) // 8
    g = prim_root(p)
    ind = np.zeros(p, dtype=np.int64)
    x = 1
    for i in range(p - 1):
        ind[x] = i % 8; x = x * g % p
    z = np.arange(1, p - 1)
    M = np.zeros((8, 8), dtype=np.int64)
    np.add.at(M, (ind[z], ind[z + 1]), 1)
    lam = np.zeros((len(E), 8), dtype=np.int64)
    for m in range(8):
        idx = (np.arange(8) - m) % 8
        Mm = M[np.ix_(idx, idx)]               # Mm[j][i] = M[j-m][i-m]
        lam[:, m] = np.einsum('aj,ji,ai->a', E, Mm, E)
    cross = E + np.roll(E, -4 * f % 8, axis=1)   # E_m + E_{m+4f}
    sols = set()
    for eps in (-1, 0, 1):
        L = lam + eps * cross
        ok = np.all(L == L[:, :1], axis=1)
        for row in E[ok]:
            pt = pat(tuple(int(v) for v in row), eps)
            if pt not in TRIV: sols.add(pt)
    ex = expected(p)
    if sols != ex:
        bad += 1; print('MISMATCH p =', p, 'found', sorted(sols), 'expected', sorted(ex))
    if sols: found_any.append((p, len(sols)))
print('bound', BOUND, 'primes with nontrivial sets:', found_any)
print('mismatches:', bad)
