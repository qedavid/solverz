"""R145: Appendix A.4 (confinement, levels, integer channels) on the stored cyclic sets, own code.

For every set of objects/ on a cyclic group Z_u (pairwise coprime dims):
 A. Theorem confinement: p odd, p^2 | u, every t = 1 + j u/p (0 < j < p): if a y in P has
    chi(f^(t)) = chi(y) chi(f) for all chi nontrivial on P, check p (p-1) n <= (u/p)(p^2-1).
 B. Proposition levels: u = p^2 w, p odd, p does not divide w, gcd(n, w) = 1, t = 1 + j p w in the decomposition
    group of every prime of n modulo u: y_g exists for each g | w; if all equal, the bound.
 C. Theorem intchannel: u = p w, gcd(p-1, 2w) = 2 (also reported: gcd(p-1, w) <= 2 only), t = 1 mod w a primitive
    root mod p in the decomposition groups: eps_g, y_g exist; if uniform, n <= 4w.
Usage: python descent.py <objects dir>
"""
import math, sys
from pathlib import Path
import numpy as np


def load(path):
    lines = path.read_text().split("\n")
    head = lines[0].split()
    dims = tuple(int(t[1:]) for t in head[0].split("x"))
    v, k, lam = (int(t) for t in head[1].strip("()").split(","))
    D = np.zeros(dims, dtype=np.int64)
    for ln in lines[1:]:
        t = ln.split()
        if t:
            D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == "+" else -1
    return dims, v, k, lam, D


def to_cyclic(a):
    u = int(np.prod(a.shape))
    out = np.zeros(u, dtype=np.int64)
    idx = np.indices(a.shape)
    pos = sum(idx[i] * (u // a.shape[i]) for i in range(a.ndim)) % u
    out[pos] = a
    return out


def primes(m):
    out, q = [], 2
    while q * q <= m:
        if m % q == 0:
            out.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        out.append(m)
    return out


def in_decomp(t, q, u):
    while u % q == 0:
        u //= q
    x, seen = 1 % u, set()
    while x not in seen:
        seen.add(x)
        x = x * q % u
    return t % u in seen


def chars(f):
    """chi_m(f) = sum_x f(x) zeta^(m x), m = 0..u-1."""
    return np.conj(np.fft.fft(f))


st = dict(A_cases=0, A_hyp=0, A_fail=0, B_cases=0, B_level_fail=0, B_uniform=0, B_fail=0,
          C_cases=0, C_level_fail=0, C_uniform=0, C_fail=0, C_weak_cases=0, C_weak_level_fail=0)
for path in sorted(Path(sys.argv[1]).glob("O*.txt"), key=lambda q: int(q.stem[1:])):
    dims, v, k, lam, D = load(path)
    if any(math.gcd(a, b) > 1 for i, a in enumerate(dims) for b in dims[i + 1:]) or v > 3000:
        continue
    f = to_cyclic(D)
    u, n = v, k - lam
    if n <= 0:
        continue
    X = chars(f)
    m = np.arange(u)
    zeta = np.exp(2j * np.pi / u)
    tol = 1e-6 * max(1, n)
    for p in primes(u):
        if p == 2:
            continue
        w2 = u // p
        # --- A and B
        if u % (p * p) == 0:
            Pgen = u // p
            nontriv = m % p != 0
            for j in range(1, p):
                t = (1 + j * (u // p)) % u
                Xt = X[(m * t) % u]          # chi_m(f^(t)) = chi_{mt}(f)
                st["A_cases"] += 1
                ys = [y for y in range(p)
                      if np.allclose(Xt[nontriv], np.exp(2j * np.pi * m[nontriv] * y * Pgen / u) * X[nontriv], atol=tol)]
                if ys:
                    st["A_hyp"] += 1
                    if p * (p - 1) * n > (u // p) * (p * p - 1):
                        st["A_fail"] += 1
                        print("confinement FAIL", path.stem, u, p, t)
                w = u // (p * p)
                if w % p == 0 or math.gcd(n, w) != 1:
                    continue
                if not all(in_decomp(t, q, u) for q in primes(n)):
                    continue
                st["B_cases"] += 1
                yg = {}
                for g in [g for g in range(1, w + 1) if w % g == 0]:
                    sel = np.array([math.gcd(int(mm), u) == g for mm in m])   # characters of order u/g
                    cand = [y for y in range(p)
                            if np.allclose(Xt[sel], np.exp(2j * np.pi * m[sel] * y * Pgen / u) * X[sel], atol=tol)]
                    if len(cand) != 1:
                        st["B_level_fail"] += 1
                        print("levels FAIL", path.stem, u, p, t, g, cand)
                    yg[g] = cand[0] if cand else None
                if len(set(yg.values())) == 1:
                    st["B_uniform"] += 1
                    if p * (p - 1) * n > (u // p) * (p * p - 1):
                        st["B_fail"] += 1
                        print("levels bound FAIL", path.stem, u, p, t)
        # --- C
        w = u // p
        if w % p == 0 or math.gcd(p - 1, w) > 2:
            continue
        strong = math.gcd(p - 1, 2 * w) == 2
        Pgen = w
        for t in range(1, u):
            if t % w != 1 % w or math.gcd(t, u) != 1:
                continue
            if len({pow(t, i, p) for i in range(p - 1)}) != p - 1:
                continue
            if not all(in_decomp(t, q, u) for q in primes(n)):
                continue
            st["C_cases" if strong else "C_weak_cases"] += 1
            Xt = X[(m * t) % u]
            lev = {}
            for g in [g for g in range(1, w + 1) if w % g == 0]:
                sel = np.array([math.gcd(int(mm), u) == g for mm in m])
                cand = [(e, y) for e in (1, -1) for y in range(p)
                        if np.allclose(Xt[sel], e * np.exp(2j * np.pi * m[sel] * y * Pgen / u) * X[sel], atol=tol)]
                if len(cand) != 1:
                    st["C_level_fail" if strong else "C_weak_level_fail"] += 1
                    print("intchannel level FAIL", path.stem, u, p, t, g, cand, "strong" if strong else "weak")
                lev[g] = cand[0] if cand else None
            if strong and len(set(lev.values())) == 1 and next(iter(lev.values())) and next(iter(lev.values()))[0] == 1:
                st["C_uniform"] += 1
                if n > 4 * w:
                    st["C_fail"] += 1
                    print("intchannel bound FAIL", path.stem, u, p, t)
print(st)
