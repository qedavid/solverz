"""R146: shared helpers. Stored sets as numpy arrays on a product of cyclic groups of prime power order."""
import re
from itertools import product
from math import gcd
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def load(o):
    L = (ROOT / "objects" / f"{o}.txt").read_text().split("\n")
    head = L[0]
    dims = tuple(int(x) for x in re.findall(r"C(\d+)", head.split("(")[0]))
    v, k, lam = (int(x) for x in re.search(r"\((-?\d+),(-?\d+),(-?\d+)\)", head).groups())
    D = np.zeros(dims, dtype=np.int64)
    for line in L[1:]:
        p = line.split()
        if not p:
            continue
        x = tuple(int(a) for a in p[:-1])
        assert len(x) == len(dims) and D[x] == 0
        D[x] = {"+": 1, "-": -1}[p[-1]]
    return dims, v, k, lam, D


def split(D):
    """Rewrite D on prod C_m as an array on prod C_{q} over prime powers q (CRT on every coordinate)."""
    dims = D.shape
    qs = []
    for m in dims:
        qs.append([p ** a for p, a in sorted(factor(m).items())] or [1])
    new = tuple(q for ql in qs for q in ql)
    E = np.zeros(new, dtype=np.int64)
    for x in product(*[range(m) for m in dims]):
        if D[x]:
            y = tuple(xi % q for xi, ql in zip(x, qs) for q in ql)
            E[y] = D[x]
    return E


def autocorr(D):
    F = np.fft.fftn(D)
    A = np.fft.ifftn(F * np.conj(F)).real
    R = np.rint(A).astype(np.int64)
    assert np.abs(A - R).max() < 1e-6
    return R


def is_sds(D, k, lam):
    R = autocorr(D)
    z = tuple(0 for _ in D.shape)
    if int(np.abs(D).sum()) != k or R[z] != k:
        return False
    R2 = R.copy()
    R2[z] = lam
    return bool((R2 == lam).all())


def all_objects():
    return [f.stem for f in sorted((ROOT / "objects").glob("O*.txt"), key=lambda p: int(p.stem[1:]))]


def selfconj(p, e):
    """p self-conjugate modulo e (on the part of e prime to p)."""
    while e % p == 0:
        e //= p
    if e == 1:
        return True
    x = p % e
    for _ in range(e):
        if (x + 1) % e == 0:
            return True
        x = x * p % e
    return False


def in_decomp(t, q, e):
    """t in the decomposition group of the prime q modulo e."""
    while e % q == 0:
        e //= q
    if e == 1:
        return True
    x = 1
    for _ in range(e):
        if (t - x) % e == 0:
            return True
        x = x * q % e
    return False


def isqrt_exact(n):
    if n < 0:
        return None
    r = int(round(n ** 0.5))
    for c in (r - 1, r, r + 1):
        if c >= 0 and c * c == n:
            return c
    return None
