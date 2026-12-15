"""R141: the statements of Section 4 tested on every set in objects/ (own code, numpy only).

For each set D on G = Z_m1 x ... x Z_mr and each coordinate-wise quotient H = Z_d1 x ... x Z_dr (d_i | m_i),
check every numbered statement of Section 4 whose hypotheses hold.  Prints one line of counts per statement:
how often the hypotheses held and how often the conclusion failed (must be 0).

Usage: python sweep.py <objects dir> [max_v]
"""
import itertools
import math
import sys
from collections import Counter
from pathlib import Path

import numpy as np

MAX_QUOT = 3000  # quotients per set, largest first skipped when v is big


def divisors(m):
    return [d for d in range(1, m + 1) if m % d == 0]


def primes_of(m):
    m = abs(m)
    out = []
    p = 2
    while p * p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        out.append(m)
    return out


def val(p, m):
    if m == 0:
        return 10 ** 9
    e = 0
    while m % p == 0:
        m //= p
        e += 1
    return e


def self_conj(p, e):
    """-1 is a power of p modulo the p-free part of e (Section 2)."""
    while e % p == 0:
        e //= p
    if e <= 2:
        return True
    x = 1
    for _ in range(e):
        x = x * p % e
        if x == e - 1:
            return True
    return False


def load(path):
    lines = path.read_text().split("\n")
    head = lines[0].split()
    dims = tuple(int(t[1:]) for t in head[0].split("x"))
    v, k, lam = (int(t) for t in head[1].strip("()").split(","))
    D = np.zeros(dims, dtype=np.int64)
    for ln in lines[1:]:
        t = ln.split()
        if not t:
            continue
        D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == "+" else -1
    assert D.size == v
    return dims, (v, k, lam), D


def autocorr(a):
    f = np.fft.fftn(a)
    return np.rint(np.fft.ifftn(f * np.conj(f)).real).astype(np.int64)


def is_sds(D, k, lam):
    ac = autocorr(D)
    exp = np.full(D.shape, lam, dtype=np.int64)
    exp[(0,) * D.ndim] = k
    return np.array_equal(ac, exp) and set(np.unique(D)) <= {-1, 0, 1}


def contract(D, dims, ds):
    """Coset sums on H = prod Z_di under x_i -> x_i mod d_i."""
    shape = []
    for m, d in zip(dims, ds):
        shape += [m // d, d]
    a = D.reshape(shape)
    return a.sum(axis=tuple(range(0, 2 * len(dims), 2)))


def exponent(ds):
    return math.lcm(*ds) if ds else 1


stats = Counter()
fails = []


def record(name, ok, info):
    stats[name, "held"] += 1
    if not ok:
        stats[name, "FAIL"] += 1
        fails.append((name, info))


def check_quotient(tag, dims, par, D, ds):
    v, k, lam = par
    n = k - lam
    s = int(D.sum())
    a = contract(D, dims, ds)
    N = a.size
    c = v // N
    eH = exponent(ds)
    flat = a.ravel()
    info = (tag, ds)
    # Result 2.5 (used everywhere)
    ac = autocorr(a)
    exp = np.full(a.shape, lam * c, dtype=np.int64)
    exp[(0,) * a.ndim] += n
    assert np.array_equal(ac, exp), info
    if N == 1:
        return
    # --- Corollary 4.2 (Turyn's congruence) and the remark for j = 1 with p | n
    turyn = {}
    for p in primes_of(n) if n else []:
        if N % p == 0 or not self_conj(p, eH):
            continue
        e = val(p, n)
        j = e // 2
        if j >= 1:
            record("cor 4.2 Turyn", len(set(int(x) % p ** j for x in flat)) == 1, info + (p, j))
            turyn[p] = j
        record("remark p | n, j = 1", len(set(int(x) % p for x in flat)) == 1, info + (p,))
        if e % 2 == 1:
            # a self-conjugate prime dividing n to an odd power: a set should not exist at all
            record("odd power of a self-conjugate prime (should never hold)", False, info + (p, e))
    # --- Lemma 4.3 (interval bound) with q = product
    if turyn and n != 0:
        q = math.prod(p ** j for p, j in turyn.items())
        t0 = int(flat[0]) % q
        S1n, S2n = s - N * t0, k + lam * (c - 1) - 2 * t0 * s + N * t0 * t0
        ok = S1n % q == 0 and S2n % (q * q) == 0
        if ok:
            S1, S2 = S1n // q, S2n // (q * q)
            lm, lp = -((c + t0) // q), (c - t0) // q
            ok = S2 <= (lm + lp) * S1 - N * lm * lp
        record("lemma 4.3 interval bound", ok, info + (q,))
    # --- Theorem 4.8 (rigidity)
    r = math.isqrt(n) if n > 0 else 0
    if n > 0 and r * r == n and math.gcd(N, r) == 1 and all(self_conj(p, eH) for p in primes_of(r)):
        vals = Counter(int(x) for x in flat)
        ok = False
        if len(vals) == 2:
            (b, nb), (o, no) = vals.most_common()
            if N == 2:
                ok = abs(b - o) == r
            else:
                ok = no == 1 and abs(o - b) == r and N * b + (o - b) == s
        record("thm 4.8 rigidity", ok, info)
    # --- Corollary 4.5 (character values), d = eH via each cyclic coordinate
    if n > 0 and r * r == n:
        f = np.fft.fftn(a)
        for idx in itertools.islice(np.ndindex(a.shape), 400):
            if not any(idx):
                continue
            d = math.lcm(*(dd // math.gcd(dd, i) for dd, i in zip(ds, idx)))
            if all(self_conj(p, d) for p in primes_of(r)):
                z = f[idx] / r
                ang = np.angle(z) * d / math.pi  # must be an integer (multiple of pi/d)
                record("cor 4.5 character values", abs(abs(z) - 1) < 1e-6 and abs(ang - round(ang)) < 1e-5,
                       info + (idx,))
    # --- setting (M): one coordinate carries the Sylow p-subgroup
    for p in primes_of(n) if n else []:
        e = val(p, n)
        b = e // 2
        pcoords = [i for i, d in enumerate(ds) if d % p == 0]
        if len(pcoords) != 1:
            continue
        i0 = pcoords[0]
        pj = ds[i0]
        if pj != p ** val(p, pj):
            # coordinate Z_(p^j * w): still a cyclic Sylow subgroup; K = Z_w x rest
            pass
        Ke = exponent([d for i, d in enumerate(ds) if i != i0] + [pj // p ** val(p, pj)])
        if not self_conj(p, Ke):
            continue
        j = val(p, pj)
        step = pj // p  # u = (p^(j-1) w) e_i0 generates P
        diff = np.roll(a, -step, axis=i0) - a
        if b >= 0:
            record("cor 4.10 Ma congruence", bool(np.all(diff % p ** b == 0)), info + (p, b))
            record("cor 4.10 p^b <= 2c", p ** b <= 2 * c, info + (p, b))
            others = [q for q in primes_of(n) if q != p and N % q and self_conj(q, eH) and val(q, n) >= 2]
            Q = math.prod(q ** (val(q, n) // 2) for q in others)
            record("prop 4.11 several primes", p ** b * Q <= 2 * c, info + (p, b, Q))
        # Lemma 4.18
        S = sum(np.roll(a, -t * step, axis=i0) for t in range(p))
        record("lemma 4.18 variation", int(((p * a - S) ** 2).sum()) == p * (p - 1) * n, info + (p,))
        if b >= 1:
            ds2 = list(ds)
            ds2[i0] = pj // p
            abar = contract(D, dims, ds2)
            ok = bool(np.all(abar % p == 0))
            if ok:
                Z = abar // p
                ok = (int(Z.sum()) * p == s and int(np.abs(Z).max()) <= c and p * int(np.abs(Z).sum()) <= k
                      and (k - p * int(np.abs(Z).sum())) % 2 == 0)
                acz = autocorr(Z) * p * p
                ez = np.full(Z.shape, lam * p * c, dtype=np.int64)
                ez[(0,) * Z.ndim] += n
                ok = ok and np.array_equal(acz, ez)
                # (c)
                qs = [q for q in primes_of(n) if q != p and Z.size % q and self_conj(q, exponent(ds2))
                      and val(q, n) >= 2]
                for q in qs:
                    if Z.size > 1:
                        record("prop 4.13(c)", len(set(int(x) % q ** (val(q, n) // 2) for x in Z.ravel())) == 1,
                               info + (p, q))
            record("prop 4.13(a) divided contraction", ok, info + (p,))
            if b >= 2 and j >= 2:
                ds3 = list(ds)
                ds3[i0] = pj // (p * p)
                a2 = contract(D, dims, ds3)
                record("prop 4.13(b)", bool(np.all(a2 % (p * p) == 0)), info + (p,))
            if N != p:
                record("prop 4.14 p | lambda c", (lam * c) % p == 0, info + (p,))
            if p == 2:
                record("cor 4.15 mod 8", (2 * s - (k + lam * (2 * c - 1))) % 8 == 0, info)
        if e % 2 == 0 and n == p ** e:
            aa = e // 2
            W = p * a - S
            nz = np.argwhere(W != 0)
            ok = len(nz) == p
            if ok:
                vals = sorted(int(W[tuple(x)]) for x in nz)
                eta = 1 if vals[-1] > 0 and vals[0] < 0 and vals.count(p ** aa) == p - 1 else -1
                want = sorted([eta * p ** aa] * (p - 1) + [-eta * p ** aa * (p - 1)])
                ok = vals == want
                others = np.delete(nz, i0, axis=1)
                ok = ok and len({tuple(x) for x in others}) == 1
                ok = ok and len({int(x[i0]) % step for x in nz}) == 1
            record("thm 4.19 block structure", ok, info + (p,))
    # --- Theorem 4.22 (Sylow divisibility): H a p-group
    pr = primes_of(N)
    if len(pr) == 1 and n != 0:
        p = pr[0]
        t = val(p, N)
        e = val(p, n)
        if p > 2:
            record("thm 4.22(a)", s % p ** min(t, (e + 1) // 2) == 0, info)
        else:
            ok = r * r == n
            if ok:
                w = val(2, r)
                ok = s % 2 ** min(t, w) == 0 and (w >= t or s % 2 ** (w + 1) != 0)
            record("thm 4.22(b)", ok, info)
    # --- Theorem 4.21 (a): elementary abelian 2-quotient (small r)
    if all(d in (1, 2) for d in ds) and n >= 0:
        rr = sum(d == 2 for d in ds)
        ok = r * r == n and any((s + r * T) % N == 0 for T in range(-(2 ** rr - 1), 2 ** rr, 2))
        record("thm 4.21(a)", ok, info)
    # --- Theorem 4.21 (c) and Theorem 4.24 (cube rule): elementary abelian 3-quotient
    if all(d in (1, 3) for d in ds) and n > 0:
        rr = sum(d == 3 for d in ds)
        ps = primes_of(n)
        big = [p for p in ps if p % 3 == 1]
        if len(big) == 1 and val(big[0], n) == 1 and all(p % 3 == 2 and val(p, n) % 2 == 0 for p in ps if p != big[0]):
            p = big[0]
            x, y = next((x, y) for x in range(1, p) for y in range(1, x + 1) if x * x - x * y + y * y == p)
            w = val(3, x * y * (x - y))
            record("thm 4.24 cube rule", rr <= 2 * w + 1, info + (p, w, rr))
        if rr <= 2:
            tr = {2 * A - B for A in range(-2 * r - 3, 2 * r + 4) for B in range(-2 * r - 3, 2 * r + 4)
                  if A * A - A * B + B * B == n}
            reach = {s % N}
            for _ in range((N - 1) // 2):
                reach = {(x + t) % N for x in reach for t in tr}
            record("thm 4.21(c)", 0 in reach, info)
    # --- Theorem 4.16 (a): quotient by an element of order 2 (H = G only)
    if N == v:
        for i, m in enumerate(dims):
            if m % 2:
                continue
            sh = np.roll(D, -(m // 2), axis=i)
            if np.all((sh - D) % 2 == 0):
                ok = lam % 2 == 0 and (k + lam) % 4 == 0
                if ok:
                    ds2 = list(dims)
                    ds2[i] = m // 2
                    Z = contract(D, dims, ds2) // 2
                    ok = is_sds(Z, (k + lam) // 4, lam // 2)
                record("thm 4.16(a) halving", ok, info + (i,))
        # (b): G = Z_2 x K with |K| odd
        ev = [i for i, m in enumerate(dims) if m % 2 == 0]
        if len(ev) == 1 and v % 4 == 2 and n % 4 == 0 and self_conj(2, exponent([m // 2 if i == ev[0] else m
                                                                                      for i, m in enumerate(dims)])):
            i = ev[0]
            m = dims[i]
            sh = np.roll(D, -(m // 2), axis=i)
            ok = bool(np.all((sh - D) % 2 == 0))
            if ok:
                T2 = D - sh  # 2T on G, antisymmetric under +h; restrict to the index-2 subgroup 2G_i x rest
                Zs, Ts = (D + sh) // 2, T2 // 2
                ok = bool(np.all((Zs == 0) | (Ts == 0)))
                Tk = np.take(Ts, range(0, m, 2), axis=i)
                Zk = np.take(Zs, range(0, m, 2), axis=i)
                ok = ok and is_sds(Tk, n // 4, 0) and is_sds(Zk, (k + lam) // 4, lam // 2)
            record("thm 4.16(b) halving", ok, info)


def main():
    folder = Path(sys.argv[1])
    max_v = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    nsets = 0
    for path in sorted(folder.glob("O*.txt"), key=lambda q: int(q.stem[1:])):
        dims, par, D = load(path)
        if par[0] > max_v:
            continue
        assert is_sds(D, par[1], par[2]), path
        nsets += 1
        quots = list(itertools.product(*(divisors(m) for m in dims)))
        for ds in quots[:MAX_QUOT]:
            check_quotient(path.stem, dims, par, D, ds)
    print("sets", nsets)
    names = sorted({k[0] for k in stats})
    for nm in names:
        print(f"{nm:55s} held {stats[nm, 'held']:7d}  failed {stats[nm, 'FAIL']}")
    for f in fails[:40]:
        print("FAIL", f)


main()
