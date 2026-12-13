"""R144: small groups as multiplication tables (index 0 = identity), abelian and nonabelian."""
import itertools

import numpy as np


def from_elements(elems, mul, ident):
    idx = {e: i for i, e in enumerate(elems)}
    assert elems[0] == ident
    v = len(elems)
    tab = np.empty((v, v), dtype=np.int64)
    for i, a in enumerate(elems):
        for j, b in enumerate(elems):
            tab[i, j] = idx[mul(a, b)]
    inv = np.array([int(np.where(tab[i] == 0)[0][0]) for i in range(v)])
    return tab, inv


def abelian(ms):
    elems = list(itertools.product(*[range(m) for m in ms]))
    return from_elements(elems, lambda a, b: tuple((x + y) % m for x, y, m in zip(a, b, ms)), tuple(0 for _ in ms))


def dihedral(m):  # (r, f): r^i f^j, f r f = r^-1
    elems = [(i, j) for j in range(2) for i in range(m)]
    def mul(a, b):
        i1, j1 = a; i2, j2 = b
        return ((i1 + (i2 if j1 == 0 else -i2)) % m, (j1 + j2) % 2)
    return from_elements(elems, mul, (0, 0))


def dicyclic(m):  # order 4m: a^i x^j, a^{2m} = 1, x^2 = a^m, x a x^-1 = a^-1
    elems = [(i, j) for j in range(2) for i in range(2 * m)]
    def mul(a, b):
        i1, j1 = a; i2, j2 = b
        if j1 == 0:
            return ((i1 + i2) % (2 * m), j2)
        # a^i1 x * a^i2 x^j2 = a^(i1 - i2) x^(1 + j2)
        i = i1 - i2
        if j2 == 1:
            return ((i + m) % (2 * m), 0)
        return (i % (2 * m), 1)
    return from_elements(elems, mul, (0, 0))


def perm_group(gens):
    n = len(gens[0])
    ident = tuple(range(n))
    seen, frontier = {ident}, [ident]
    while frontier:
        new = []
        for p in frontier:
            for g in gens:
                q = tuple(p[g[i]] for i in range(n))
                if q not in seen:
                    seen.add(q); new.append(q)
        frontier = new
    elems = [ident] + sorted(seen - {ident})
    return from_elements(elems, lambda a, b: tuple(a[b[i]] for i in range(n)), ident)


def semidirect_gendihedral(ms):  # A abelian, A x| Z2 by inversion
    A = list(itertools.product(*[range(m) for m in ms]))
    elems = [(a, j) for j in range(2) for a in A]
    def mul(x, y):
        (a, j1), (b, j2) = x, y
        bb = b if j1 == 0 else tuple((-t) % m for t, m in zip(b, ms))
        return (tuple((s + t) % m for s, t, m in zip(a, bb, ms)), (j1 + j2) % 2)
    return from_elements(elems, mul, (tuple(0 for _ in ms), 0))


def direct(t1, t2):
    (a, ia), (b, ib) = t1, t2
    va, vb = len(a), len(b)
    tab = np.empty((va * vb, va * vb), dtype=np.int64)
    for i in range(va * vb):
        for j in range(va * vb):
            tab[i, j] = a[i // vb, j // vb] * vb + b[i % vb, j % vb]
    inv = np.array([ia[i // vb] * vb + ib[i % vb] for i in range(va * vb)])
    return tab, inv


def abelian_types(v):
    """All abelian groups of order v as lists of invariant factors."""
    def parts(n, maxp=None):
        """Partitions of n into parts <= maxp."""
        if n == 0:
            yield []
            return
        for p in range(min(n, maxp or n), 0, -1):
            for rest in parts(n - p, p):
                yield [p] + rest
    fac, x, p = {}, v, 2
    while x > 1:
        while x % p == 0:
            fac[p] = fac.get(p, 0) + 1; x //= p
        p += 1
    per_p = [[[q ** e for e in part] for part in parts(a)] for q, a in fac.items()]
    out = []
    for combo in itertools.product(*per_p):
        cyc = [c for part in combo for c in part]
        out.append(sorted(cyc))
    return out


def nonabelian_small():
    """Nonabelian groups of order <= 18 used for the any-group claim (3)."""
    S3 = dihedral(3)
    gs = {
        "S3": S3, "D4": dihedral(4), "Q8": dicyclic(2), "D5": dihedral(5),
        "A4": perm_group([(1, 2, 0, 3), (1, 0, 3, 2)]), "Dic3": dicyclic(3), "D6": dihedral(6),
        "D7": dihedral(7), "D8": dihedral(8), "Q16": dicyclic(4), "Z2xD4": direct(abelian([2]), dihedral(4)),
        "Z2xQ8": direct(abelian([2]), dicyclic(2)), "D9": dihedral(9), "Z3xS3": direct(abelian([3]), S3),
        "Dih(Z3^2)": semidirect_gendihedral([3, 3]),
    }
    for name, (tab, inv) in gs.items():
        v = len(tab)
        assert all(tab[0, j] == j and tab[j, 0] == j for j in range(v)), name
        assert all(tab[i, inv[i]] == 0 for i in range(v)), name
        assert not np.array_equal(tab, tab.T), name + " should be nonabelian"
    return gs
