"""Re-run of the search in the last sentence of Section 9.5: signed unions eps[0] + sum eps_i C_i of the
cyclotomic classes of order 8 in GF(q), q = 1 mod 8 a prime power that is not prime, q <= bound.
Prints every signed difference set found that is not trivial (0, +-[0], +-G, +-(G-[0]), +-(G-2[0])) and does
not have the parameters (q, q-1, -1)."""
import sys, itertools, random
import numpy as np
BOUND = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
def isprime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True
def prime_powers(b):
    out = []
    for p in range(3, b + 1):
        if not isprime(p): continue
        q = p * p; d = 2
        while q <= b:
            if q % 8 == 1: out.append((q, p, d))
            q *= p; d += 1
    return sorted(out)
def log_table(p, d):
    q = p ** d
    rng = random.Random(1)
    while True:
        c = [rng.randrange(p) for _ in range(d)]
        if c[0] == 0: continue
        # element = sum a_i x^i encoded as sum a_i p^i; multiply by x modulo x^d + c_{d-1}x^{d-1} + ... + c_0
        def mulx(e):
            digs = [(e // p ** i) % p for i in range(d)]
            top = digs[-1]
            nd = [0] + digs[:-1]
            nd = [(nd[i] - top * c[i]) % p for i in range(d)]
            return sum(nd[i] * p ** i for i in range(d))
        ind = -np.ones(q, dtype=np.int64); e = 1; ok = True
        for i in range(q - 1):
            if ind[e] != -1: ok = False; break
            ind[e] = i; e = mulx(e)
        if ok and e == 1: return ind
E = np.array(list(itertools.product((-1, 0, 1), repeat=8)), dtype=np.int64)
for q, p, d in prime_powers(BOUND):
    f = (q - 1) // 8
    ind = log_table(p, d)
    cls = ind % 8
    z = np.arange(1, q)
    zp1 = z - (z % p) + ((z % p) + 1) % p          # z + 1: add 1 to the constant digit
    mask = zp1 != 0
    M = np.zeros((8, 8), dtype=np.int64)
    np.add.at(M, (cls[z[mask]], cls[zp1[mask]]), 1)
    lam = np.zeros((len(E), 8), dtype=np.int64)
    for m in range(8):
        idx = (np.arange(8) - m) % 8
        lam[:, m] = np.einsum('aj,ji,ai->a', E, M[np.ix_(idx, idx)], E)
    cross = E + np.roll(E, -4 * f % 8, axis=1)
    found = set()
    for eps in (-1, 0, 1):
        L = lam + eps * cross
        ok = np.all(L == L[:, :1], axis=1)
        for row in E[ok]:
            k = abs(eps) + f * int(np.abs(row).sum())
            lm = int(L[ok][0, 0]) if False else None
            r = tuple(int(x) for x in row)
            lamv = int((lam[ (E == row).all(axis=1) ][0] + eps * cross[(E == row).all(axis=1)][0])[0])
            triv = (all(x == 0 for x in r) or (all(abs(x) == 1 for x in r) and len(set(r)) == 1))
            if triv: continue
            if (k, lamv) == (q - 1, -1): continue
            found.add((k, lamv, r, eps))
    params = sorted({(q, k, l) for k, l, r, e in found})
    print(q, 'nontrivial, non-(q,q-1,-1) sets:', len(found), 'parameters', params)
