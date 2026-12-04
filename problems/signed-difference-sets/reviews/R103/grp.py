"""Small abelian groups Z_m1 x ... x Z_mr, RDS and SDS checks (independent of the Lean code)."""
import itertools
import numpy as np


class Group:
    def __init__(self, mods):
        self.mods = tuple(mods)
        self.elems = list(itertools.product(*[range(m) for m in mods]))
        self.idx = {e: i for i, e in enumerate(self.elems)}
        self.v = len(self.elems)

    def add(self, a, b):
        return tuple((x + y) % m for x, y, m in zip(a, b, self.mods))

    def sub(self, a, b):
        return tuple((x - y) % m for x, y, m in zip(a, b, self.mods))

    def zero(self):
        return tuple(0 for _ in self.mods)

    def closure(self, gens):
        S = {self.zero()}
        frontier = [self.zero()]
        while frontier:
            new = []
            for s in frontier:
                for g in gens:
                    t = self.add(s, g)
                    if t not in S:
                        S.add(t)
                        new.append(t)
            frontier = new
        return frozenset(S)

    def cyclic(self, g):
        out, x = [self.zero()], g
        while x != self.zero():
            out.append(x)
            x = self.add(x, g)
        return out

    def subgroups(self, order=None):
        """All subgroups (of the given order): chains S -> S + <g>, kept to orders dividing `order`."""
        z = frozenset([self.zero()])
        seen, stack = {z}, [z]
        while stack:
            S = stack.pop()
            for g in self.elems:
                if g in S:
                    continue
                T = frozenset(self.add(s, c) for s in S for c in self.cyclic(g))
                if order is not None and order % len(T):
                    continue
                if T not in seen:
                    seen.add(T)
                    stack.append(T)
        return [S for S in seen if order is None or len(S) == order]


def is_rds(G, R, N, lam):
    """Direct definition: g != 0 is x - y (x, y in R) lam times if g not in N, 0 times if g in N."""
    z = G.zero()
    if z not in N or any(G.sub(x, y) not in N for x in N for y in N):
        return False
    cnt = {}
    for x in R:
        for y in R:
            d = G.sub(x, y)
            cnt[d] = cnt.get(d, 0) + 1
    for g in G.elems:
        if g == z:
            continue
        want = 0 if g in N else lam
        if cnt.get(g, 0) != want:
            return False
    return True


def corr_direct(G, D):
    """sum_x D(x) D(x+g), by definition."""
    return {g: sum(D[x] * D[G.add(x, g)] for x in G.elems) for g in G.elems}


def corr_fft(G, D):
    A = np.zeros(G.mods)
    for x, s in D.items():
        A[x] = s
    F = np.fft.fftn(A)
    C = np.fft.ifftn(np.conj(F) * F).real
    Ci = np.rint(C).astype(np.int64)
    assert np.abs(C - Ci).max() < 1e-6
    return Ci


def sds_params(G, D, fft=True):
    """(k, lam) if D (dict elem -> -1/0/1) is an SDS, else None."""
    k = sum(1 for x in G.elems if D[x] != 0)
    if fft:
        C = corr_fft(G, D)
        z = G.zero()
        assert C[z] == k
        vals = {int(C[g]) for g in G.elems if g != z}
    else:
        c = corr_direct(G, D)
        assert c[G.zero()] == k
        vals = {c[g] for g in G.elems if g != G.zero()}
    if len(vals) == 1:
        return (k, vals.pop())
    if len(vals) == 0:
        return (k, None)  # trivial group
    return None


def combo(G, R, N, a, b, c):
    D = {}
    for x in G.elems:
        val = a + b * (x in R) + c * (x in N)
        if val not in (-1, 0, 1):
            return None
        D[x] = val
    return D
