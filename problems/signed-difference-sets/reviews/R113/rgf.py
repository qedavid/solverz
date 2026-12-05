"""Refuter's own GF(2^k) arithmetic and checks; shares no code with scratch/nl."""
import numpy as np


def clmul_mod(a, b, mod, k):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if (a >> k) & 1:
            a ^= mod
    return r


def is_primitive(mod, k):
    """x generates GF(2)[x]/(mod)^* (then mod is irreducible and primitive)."""
    order = (1 << k) - 1
    x, seen = 1, 0
    for i in range(order):
        x = clmul_mod(x, 2, mod, k)
        if x == 1:
            return i + 1 == order
    return False


def primitive_polys(k):
    return [m for m in range((1 << k) | 1, 1 << (k + 1), 2) if is_primitive(m, k)]


class Field:
    def __init__(self, k, mod):
        assert is_primitive(mod, k)
        self.k, self.mod, self.size = k, mod, 1 << k
        self.powtab = [1]
        for _ in range(self.size - 2):
            self.powtab.append(clmul_mod(self.powtab[-1], 2, mod, k))
        self.dlog = {v: i for i, v in enumerate(self.powtab)}

    def mul(self, a, b):
        return clmul_mod(a, b, self.mod, self.k)

    def power(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            e >>= 1
        return r


def fwht(vec):
    """In-place style Walsh-Hadamard transform, exact int64."""
    a = np.array(vec, dtype=np.int64)
    n = a.size
    step = 1
    while step < n:
        for start in range(0, n, 2 * step):
            lo = a[start:start + step].copy()
            hi = a[start + step:start + 2 * step].copy()
            a[start:start + step] = lo + hi
            a[start + step:start + 2 * step] = lo - hi
        step *= 2
    return a


def pds_params_direct(elements, order):
    """For an elementary abelian 2-group Z_2^d written as ints with xor: returns (k, set of counts at g in D, set at g not in D, g != 0)."""
    D = np.array(sorted(set(elements)), dtype=np.int64)
    ind = np.zeros(order, dtype=np.int8)
    ind[D] = 1
    inside, outside = set(), set()
    for g in range(1, order):
        c = int(ind[D ^ g].sum(dtype=np.int64))
        (inside if ind[g] else outside).add(c)
    return len(D), inside, outside


def nl_params(n, r):
    return (n * n, r * (n + 1), r * r + 3 * r - n, r * r + r)
