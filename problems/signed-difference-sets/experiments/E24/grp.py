"""Finite abelian groups ⊕ Z_{n_j}, automorphisms as integer matrices, orbits, character data.

Elements are indexed in mixed radix, last coordinate fastest. The pairing is
<a, x> = Σ_j a_j x_j (E / n_j) mod E, E = exp(G); characters are indexed like elements.
"""
from math import gcd
from functools import reduce
import numpy as np


def lcm(a, b):
    return a * b // gcd(a, b)


class Ab:
    def __init__(self, inv):
        self.inv = list(inv)
        self.d = len(inv)
        self.v = int(np.prod(inv))
        self.E = reduce(lcm, inv, 1)
        self.w = np.array([self.E // n for n in inv], dtype=np.int64)
        idx = np.arange(self.v)
        coords = np.zeros((self.v, self.d), dtype=np.int64)
        rest = idx.copy()
        for j in reversed(range(self.d)):
            coords[:, j] = rest % inv[j]
            rest //= inv[j]
        self.coords = coords
        self.radix = np.array([int(np.prod(inv[j + 1:])) for j in range(self.d)], dtype=np.int64)
        self.mods = np.array(inv, dtype=np.int64)
        self._pair = None

    def index(self, c):
        c = np.asarray(c, dtype=np.int64) % self.mods
        return c @ self.radix

    def valid(self, M):
        M = np.asarray(M, dtype=np.int64)
        for i in range(self.d):
            for j in range(self.d):
                if (M[i, j] * self.inv[j]) % self.inv[i] != 0:
                    return False
        return True

    def perm(self, M):
        """Permutation x -> M x; raises unless M is an automorphism."""
        M = np.asarray(M, dtype=np.int64)
        assert self.valid(M), "not a homomorphism"
        img = (self.coords @ M.T) % self.mods
        p = img @ self.radix
        assert len(set(p.tolist())) == self.v, "not bijective"
        return p

    def add_table_row(self, g):
        c = (self.coords + self.coords[g]) % self.mods
        return c @ self.radix

    def pairing(self):
        if self._pair is None:
            A = self.coords * self.w  # v x d
            self._pair = (A @ self.coords.T) % self.E  # [a, x]
        return self._pair

    def char_order(self, a):
        c = self.coords[a]
        return reduce(lcm, [n // gcd(n, int(x)) for n, x in zip(self.inv, c)], 1)

    def elem_order(self, x):
        return self.char_order(x)


def orbits_from_perms(v, perms):
    parent = list(range(v))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for p in perms:
        for x in range(v):
            a, b = find(x), find(int(p[x]))
            if a != b:
                parent[a] = b
    groups = {}
    for x in range(v):
        groups.setdefault(find(x), []).append(x)
    orbs = sorted(groups.values(), key=lambda o: (min(o) != 0, len(o), min(o)))
    return orbs


def cyclo_reduce(counts, o, p):
    """counts over Z_o (exponents of zeta_o) -> power-basis coefficients mod Phi_o, o = p^e or 1."""
    if o == 1:
        return np.array([counts.sum(axis=-1)]).T if counts.ndim > 1 else np.array([counts.sum()])
    e = 0
    t = o
    while t > 1:
        t //= p
        e += 1
    q = o // p  # p^(e-1)
    phi = o - q
    c = counts.astype(np.int64).copy()
    out = c[..., :phi].copy()
    for u in range(phi, o):
        for j in range(p - 1):
            out[..., u - phi + j * q] -= c[..., u]
    return out


class Partition:
    """Orbit partition of G with character data."""

    def __init__(self, G, orbs, p):
        self.G, self.orbs, self.p = G, orbs, p
        self.r = len(orbs)
        self.sizes = np.array([len(o) for o in orbs])
        v = G.v
        self.orbit_of = np.zeros(v, dtype=np.int64)
        for i, o in enumerate(orbs):
            self.orbit_of[o] = i
        T = G.pairing()
        # complex character sums per orbit: P[i, a]
        Z = np.exp(2j * np.pi * T / G.E)
        Ind = np.zeros((self.r, v))
        Ind[self.orbit_of, np.arange(v)] = 1
        P = Ind @ Z.T  # P[i, a] = sum_{x in O_i} chi_a(x)
        # dedupe columns (character a and its conjugate give the same |.|)
        key = {}
        cols = []
        for a in range(v):
            col = P[:, a]
            k1 = tuple(np.round(col.real, 6)) + tuple(np.round(np.abs(col.imag), 6))
            if k1 not in key:
                key[k1] = a
                cols.append(a)
        self.cols = cols  # representative characters (includes a = 0)
        self.P = P[:, cols]
        self.T = T

    def modp_rows(self):
        """Integer rows c with sum_i eps_i c[i] = power-basis coefficient of chi(D), for each column."""
        G, p = self.G, self.p
        rows = []
        for a in self.cols:
            o = G.char_order(a)
            step = G.E // o
            counts = np.zeros((self.r, o), dtype=np.int64)
            t = self.T[a] // step
            np.add.at(counts, (self.orbit_of, t), 1)
            coef = cyclo_reduce(counts, o, p)  # r x phi
            for j in range(coef.shape[1]):
                rows.append(coef[:, j])
        return np.array(rows)


def rref_mod(A, p):
    A = np.array(A, dtype=np.int64) % p
    rows, cols = A.shape
    piv = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        k = r + nz[0]
        A[[r, k]] = A[[k, r]]
        inv = pow(int(A[r, c]), p - 2, p)
        A[r] = (A[r] * inv) % p
        others = np.nonzero(A[:, c])[0]
        for i in others:
            if i != r:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        piv.append(c)
        r += 1
    return A[:r], piv


def is_sds(G, D, k, lam):
    D = np.asarray(D, dtype=np.int64)
    if int(np.count_nonzero(D)) != k:
        return False
    for g in range(1, G.v):
        sh = G.add_table_row(g)
        if int(D @ D[sh]) != lam:
            return False
    return True


def vp(x, p):
    x = int(x)
    if x == 0:
        return 99
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def echelon_mod_pa(A, p, a):
    """Echelon form over Z/p^a: pivot rows have zeros left of the pivot; pivot entry of minimal valuation."""
    m = p ** a
    A = np.array(A, dtype=np.int64) % m
    rows, cols = A.shape
    piv = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        col = A[r:, c]
        nz = np.nonzero(col)[0]
        if len(nz) == 0:
            continue
        vals = [vp(col[i], p) for i in nz]
        k = r + nz[int(np.argmin(vals))]
        A[[r, k]] = A[[k, r]]
        v = vp(A[r, c], p)
        u = (int(A[r, c]) // p ** v) % m
        uinv = pow(u, -1, m)
        below = r + 1 + np.nonzero(A[r + 1:, c])[0]
        for i in below:
            w = (int(A[i, c]) // p ** v) % m
            f = (w * uinv) % m
            A[i] = (A[i] - f * A[r]) % m
        piv.append(c)
        r += 1
    return A[:r], piv
