"""R134: index and structure of the Stickelberger lattice L (adic.md 2.3/2.6/2.8a): integer antisymmetric valuation
patterns, at the g primes above 2 of K_p, of quotients of Gauss sums g(omega^(-cN)) over F_(2^f) (Stickelberger:
v at the b-th prime = s_2(b c N mod 2^f - 1)). Compared with h^- from hminus.py.
usage: python stickel_index.py"""
from r134nt import order, factor

def s2(x): return bin(x).count('1')

def hnf_rows(rows):
    """row-style Hermite reduction over Z; returns a square basis (upper triangular) of the row lattice"""
    rows = [r[:] for r in rows if any(r)]; n = len(rows[0]); basis = []
    col = 0
    while rows and col < n:
        piv = [r for r in rows if r[col] != 0]
        rest = [r for r in rows if r[col] == 0]
        while len(piv) > 1:
            piv.sort(key=lambda r: abs(r[col]))
            a = piv[0]
            new = [a]
            for r in piv[1:]:
                q = r[col] // a[col]
                r2 = [x - q * y for x, y in zip(r, a)]
                (new if r2[col] != 0 else rest).append(r2)
            piv = new
        if piv: basis.append(piv[0])
        rows = [r for r in rest if any(r)]; col += 1
    return basis

def snf_diag(B):
    """invariant factors of a square integer matrix (simple elimination with gcd steps)"""
    import math
    A = [r[:] for r in B]; n = len(A); d = []
    for k in range(n):
        while True:
            # bring the smallest nonzero entry of the submatrix to (k, k)
            best = None
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] and (best is None or abs(A[i][j]) < abs(A[best[0]][best[1]])): best = (i, j)
            if best is None: return d + [0] * (n - k)
            i, j = best; A[k], A[i] = A[i], A[k]
            for r in A: r[k], r[j] = r[j], r[k]
            done = True
            for i in range(k + 1, n):
                q = A[i][k] // A[k][k]
                A[i] = [x - q * y for x, y in zip(A[i], A[k])]
                if A[i][k]: done = False
            for j in range(k + 1, n):
                q = A[k][j] // A[k][k]
                for r in A: r[j] -= q * r[k]
                if A[k][j]: done = False
            if done:
                if all(A[i][j] % A[k][k] == 0 for i in range(k + 1, n) for j in range(k + 1, n)): break
                for i in range(k + 1, n):
                    if any(A[i][j] % A[k][k] for j in range(k + 1, n)):
                        A[k] = [x + y for x, y in zip(A[k], A[i])]; break
        d.append(abs(A[k][k]))
    return d

for p in (151, 2143):
    f = order(2, p); g = (p - 1) // f; q = 2 ** f; N = (q - 1) // p
    sub = {pow(2, i, p) for i in range(f)}
    reps = []; seen = set()
    for a in range(1, p):
        if a in seen: continue
        coset = {a * s % p for s in sub}; seen |= coset; reps.append(a)
    assert len(reps) == g
    pos = []; seenpm = set()                 # one representative b of each pair {b, -b}
    for b in reps:
        if b in seenpm: continue
        pos.append(b); seenpm |= {b * s % p for s in sub} | {(-b) * s % p for s in sub}
    r = len(pos); assert r == g // 2
    pat = [[s2(b * c % p * N % (q - 1)) for b in pos] for c in reps]
    for c in reps:
        for b in pos: assert s2(b * c % p * N % (q - 1)) + s2((-b) * c % p * N % (q - 1)) == f
    gens = [[x - y for x, y in zip(pc, pat[0])] for pc in pat[1:]]
    B = hnf_rows(gens)
    assert len(B) == r
    idx = 1
    for i in range(r): idx *= B[i][i]
    d = snf_diag(B)
    print(f'p={p}: f={f}, g={g}, rank {r}: [Z^r : L] = {abs(idx)} = {factor(abs(idx))}; invariant factors > 1: '
          f'{[x for x in d if x != 1]}')
