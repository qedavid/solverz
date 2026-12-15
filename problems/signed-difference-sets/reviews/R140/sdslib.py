"""Small library for R140: abelian groups Z_m1 x ... x Z_mr, SDS objects, group-ring helpers (numpy)."""
from __future__ import annotations

import itertools
import math
import os
import re

import numpy as np


class Group:
    """Finite abelian group Z_m1 x ... x Z_mr; elements are indices 0..v-1 (mixed radix)."""

    def __init__(self, moduli: list[int]):
        self.mods = list(moduli)
        self.v = math.prod(self.mods) if self.mods else 1
        self.elems = list(itertools.product(*[range(m) for m in self.mods]))
        self.index = {e: i for i, e in enumerate(self.elems)}
        arr = np.array(self.elems, dtype=np.int64).reshape(self.v, len(self.mods))
        m = np.array(self.mods, dtype=np.int64)
        # addition table add[i, j] = index(e_i + e_j)
        s = (arr[:, None, :] + arr[None, :, :]) % m
        self.add = self._idx(s)
        self.neg = self._idx((-arr) % m)
        self.arr = arr
        self.exp = math.lcm(*self.mods) if self.mods else 1

    def _idx(self, a: np.ndarray) -> np.ndarray:
        w = np.ones(len(self.mods), dtype=np.int64)
        for i in range(len(self.mods) - 2, -1, -1):
            w[i] = w[i + 1] * self.mods[i + 1]
        return (a * w).sum(axis=-1)

    def mul(self, t: int) -> np.ndarray:
        """Index of t*x for every x."""
        return self._idx((self.arr * t) % np.array(self.mods, dtype=np.int64))

    def name(self) -> str:
        return "x".join(f"C{m}" for m in self.mods)


def autocorr(G: Group, a: np.ndarray) -> np.ndarray:
    """c[g] = sum_x a(x) a(x+g)."""
    c = np.zeros(G.v, dtype=np.int64)
    for g in range(G.v):
        c[g] = int((a * a[G.add[:, g]]).sum())
    return c


def sds_params(G: Group, D: np.ndarray):
    """Return (k, lam) if D is an SDS, else None."""
    c = autocorr(G, D)
    k = int((D != 0).sum())
    if G.v == 1:
        return k, 0
    lam = int(c[1])
    if np.all(c[1:] == lam) and c[0] == k:
        return k, lam
    return None


def load_objects(folder: str):
    """Yield (name, Group, D, (v, k, lam)) for every objects/O*.txt."""
    for fn in sorted(os.listdir(folder), key=lambda s: int(re.sub(r"\D", "", s) or 0)):
        if not fn.endswith(".txt"):
            continue
        with open(os.path.join(folder, fn), encoding="utf-8") as fh:
            lines = [ln.strip() for ln in fh if ln.strip()]
        head = lines[0]
        m = re.match(r"(\S+)\s+\((\-?\d+),(\-?\d+),(\-?\d+)\)", head)
        if not m:
            continue
        mods = [int(x) for x in re.findall(r"C(\d+)", m.group(1))]
        G = Group(mods)
        D = np.zeros(G.v, dtype=np.int64)
        for ln in lines[1:]:
            parts = ln.split()
            coords = tuple(int(x) for x in parts[:-1])
            D[G.index[coords]] = 1 if parts[-1] == "+" else -1
        yield fn, G, D, (int(m.group(2)), int(m.group(3)), int(m.group(4)))


def quotient_maps(G: Group):
    """Some surjections G -> H: reduce one coordinate mod a proper divisor (> 1), or drop a coordinate.
    Yields (desc, H, pi) with pi[x] = index in H."""
    for i, m in enumerate(G.mods):
        for d in range(1, m):
            if m % d:
                continue
            mods = list(G.mods)
            mods[i] = d
            mods2 = [x for x in mods if x > 1]
            H = Group(mods2)
            img = G.arr.copy()
            img[:, i] %= d
            keep = [j for j, x in enumerate(mods) if x > 1]
            pi = H._idx(img[:, keep]) if keep else np.zeros(G.v, dtype=np.int64)
            yield f"coord{i} mod {d}", H, pi


def contract(H: Group, pi: np.ndarray, D: np.ndarray) -> np.ndarray:
    a = np.zeros(H.v, dtype=np.int64)
    np.add.at(a, pi, D)
    return a
