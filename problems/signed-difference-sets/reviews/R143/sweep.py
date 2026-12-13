"""R143: the statements of Sections 5 and 6 tested on every set in objects/ (own code, numpy only).

For each set D on G = Z_m1 x ... x Z_mr, check every numbered statement of the two sections whose hypotheses
hold.  Prints one line per statement: how often the hypotheses held, how often the conclusion failed (must be 0).

Usage: python sweep.py <objects dir> [max_v]
"""
import itertools
import math
import sys
from collections import Counter
from pathlib import Path

import numpy as np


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
    e = 0
    while m and m % p == 0:
        m //= p
        e += 1
    return e


def phi(m):
    r = m
    for p in primes_of(m):
        r = r // p * (p - 1)
    return r


def powers_mod(q, e):
    """{q^f mod e : f >= 0}."""
    out = set()
    x = 1 % e
    while x not in out:
        out.add(x)
        x = x * q % e
    return out


def in_M(t, n, e):
    """t in M(n, e): every prime q | n has f >= 0 with t = q^f (mod e)."""
    return all(t % e in powers_mod(q, e) for q in primes_of(n))


def in_decomp(t, q, u):
    """t in the decomposition group of q modulo u (Section 2): t = q^f modulo the q-free part of u."""
    while u % q == 0:
        u //= q
    return t % u in powers_mod(q, u)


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
    return dims, v, k, lam, D


def xcorr(a, b):
    """c(g) = sum_y a(y + g) b(y), exact integers."""
    c = np.fft.ifftn(np.fft.fftn(a) * np.conj(np.fft.fftn(b))).real
    return np.rint(c).astype(np.int64)


def is_sds(D, k, lam):
    c = xcorr(D, D)
    want = np.full(D.shape, lam, dtype=np.int64)
    want[(0,) * D.ndim] = k
    return np.array_equal(c, want) and int(np.abs(D).sum()) == k


def mult(a, t):
    """a^(t): the coefficient of t x is a(x) (t prime to the group order)."""
    idx = np.indices(a.shape)
    out = np.zeros_like(a)
    tgt = tuple((idx[i] * t) % a.shape[i] for i in range(a.ndim))
    out[tgt] = a
    return out


def contract(D, dims, qd):
    """Coset sums on the coordinate-wise quotient with dims qd (qd[i] | dims[i])."""
    a = D
    for i, (m, d) in enumerate(zip(dims, qd)):
        a = np.moveaxis(a, i, 0)
        a = a.reshape((m // d, d) + a.shape[1:]).sum(axis=0)
        a = np.moveaxis(a, 0, i)
    return a


def to_cyclic(a):
    """Pairwise coprime dims: the isomorphism to Z_u, x -> sum x_i u/d_i."""
    u = int(np.prod(a.shape))
    out = np.zeros(u, dtype=np.int64)
    idx = np.indices(a.shape)
    pos = sum(idx[i] * (u // a.shape[i]) for i in range(a.ndim)) % u
    out[pos] = a
    return out


def split_p(a, p):
    """a on prod Z_mi with p || prod mi: the array A[j, y] on Z_p x V."""
    i = [j for j, m in enumerate(a.shape) if m % p == 0]
    assert len(i) == 1
    i = i[0]
    m = a.shape[i]
    b = np.moveaxis(a, i, 0)
    A = np.zeros((p, m // p) + b.shape[1:], dtype=np.int64)
    x = np.arange(m)
    A[x % p, x % (m // p)] = b
    return A


def F_schmidt(v, n):
    """F(v, n) of Tan 2018, Definition 2.10 (Schmidt)."""
    Dn = primes_of(n)
    res = 1
    for r in primes_of(v):
        if r == 2:
            if Dn == [2]:
                b = 2
            else:
                b = 0
                for q in Dn:
                    if q == 2:
                        continue
                    mu = 4 * math.prod(p for p in primes_of(v) if p not in (2, q))
                    b = max(b, val(2, q * q - 1) + val(2, order(q, mu)) - 1)
        else:
            if Dn == [r]:
                b = 1
            else:
                b = 0
                for q in Dn:
                    if q == r:
                        continue
                    if v % 2 == 1 or q == 2:
                        mu = math.prod(p for p in primes_of(v) if p != q)
                    else:
                        mu = 4 * math.prod(p for p in primes_of(v) if p not in (2, q))
                    b = max(b, val(r, q ** (r - 1) - 1) + val(r, order(q, mu)))
        res *= r ** b
    return math.gcd(v, res)


def order(q, m):
    if m == 1:
        return 1
    x, o = q % m, 1
    while x != 1:
        x = x * q % m
        o += 1
    return o


def chain_Fs(u, n, four=False):
    """All F reachable from u by the steps of Corollary 6.3 (four=True: 4 | d instead of 8 | d at p = 2)."""
    rad = primes_of(u)
    seen = {u}
    todo = [u]
    while todo:
        d = todo.pop()
        for p in primes_of(d):
            if d % (p * p):
                continue
            if p == 2 and d % (4 if four else 8):
                continue
            d1 = d // p
            if any(d1 % r for r in rad):
                continue
            ok = True
            for q in primes_of(n):
                if not any(math.gcd(t, u) == 1 and in_decomp(t, q, u) for t in range(1 + d1, u + 1 + d1, d)):
                    ok = False
                    break
            if ok and d1 not in seen:
                seen.add(d1)
                todo.append(d1)
    return seen


def main():
    objdir = Path(sys.argv[1])
    max_v = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
    hyp = Counter()
    bad = Counter()
    notes = []
    nsets = 0
    for path in sorted(objdir.glob("O*.txt"), key=lambda q: int(q.stem[1:])):
        dims, v, k, lam, D = load(path)
        if v > max_v:
            continue
        if not is_sds(D, k, lam):
            notes.append(f"{path.name}: not an SDS as stored")
            continue
        nsets += 1
        n = k - lam
        s = int(D.sum())
        expG = math.lcm(*dims)
        pn = primes_of(n)

        # Theorem 5.3 (Wilbrink at 2)
        if v % 2 == 1 and n % 4 == 2 and math.gcd(v, n) == 1 and in_M(2, n, expG):
            hyp["5.3 Wilbrink"] += 1
            if 2 * k not in (v - 1, v + 1):
                bad["5.3 Wilbrink"] += 1
            # some translate has D + D^(-1) = G - 1 (mod 2)
            found = False
            for g in itertools.product(*[range(m) for m in dims]):
                T = np.roll(D, g, axis=tuple(range(D.ndim)))
                Tm = mult(T, -1)
                W = (T + Tm) % 2
                want = np.ones(dims, dtype=np.int64)
                want[(0,) * D.ndim] = 0
                if np.array_equal(W, want):
                    found = True
                    break
            hyp["5.3 display D + D^(-1) = G - 1 mod 2"] += 1
            if not found:
                bad["5.3 display D + D^(-1) = G - 1 mod 2"] += 1

        quots = list(itertools.product(*[divisors(m) for m in dims]))
        for qd in quots:
            h = int(np.prod(qd))
            if h == 1:
                continue
            c = v // h
            a = contract(D, dims, qd)
            expH = math.lcm(*qd)
            # Remark 5.4
            if h % 2 == 1 and math.gcd(h, n) == 1 and n % 4 == 2 and in_M(2, n, expH):
                hyp["5.4 Wilbrink on a quotient"] += 1
                om = int((a % 2).sum())
                if not (2 * om in (h - 1, h + 1) and om <= k and (om - k) % 2 == 0
                        and om <= n + lam * c and (om - n - lam * c) % 4 == 0):
                    bad["5.4 Wilbrink on a quotient"] += 1

            # Theorem 5.6, Corollary 5.9, Theorem 5.10 on Z_p x V (D itself and its contractions)
            for p in pn:
                if n % (p * p) == 0 or h % p or h % (p * p) == 0:
                    continue
                A = split_p(a, p)
                V = A.shape[1:]
                w = int(np.prod(V))
                z = A.reshape(p, -1).sum(axis=1)
                mu = lam * c
                # twist y -> p^f y on V
                expV = math.lcm(*V)
                fs = sorted({(p ** f) % expV if expV > 1 else 0 for f in range(0, 3)})
                tw = {}
                for f in range(0, 3):
                    tw[f] = np.stack([mult(A[j], p ** f) for j in range(p)]) if expV > 1 else A
                for f in range(0, 3):
                    for i in range(p):
                        for j in range(p):
                            cc = xcorr(tw[f][i], A[j])
                            hyp["5.6 slice congruences"] += 1
                            if np.any((w * cc - int(z[i]) * int(z[j])) % p):
                                bad["5.6 slice congruences"] += 1
                if h == v:
                    kap = np.abs(A).reshape(p, -1).sum(axis=1)
                    for j in range(p):
                        hyp["5.9 slice weights"] += 1
                        if not (abs(int(z[j])) <= kap[j] <= w and (kap[j] - z[j]) % 2 == 0
                                and (w * kap[j] - z[j] ** 2) % p == 0):
                            bad["5.9 slice weights"] += 1
                    if int(kap.sum()) != k:
                        bad["5.9 slice weights"] += 1
                    # Corollary 5.7 must not apply to a stored set
                    hyp["5.7 hypotheses on a stored set (must be 0)"] += int(3 <= w <= p - 2)
                    # the two bounds quoted from 4ndrxxs: p < w (w > 1), p < 2n/p
                    if w > 1:
                        hyp["quoted: p < w and p < 2n/p"] += 1
                        if not (p < w and p * p < 2 * n):
                            bad["quoted: p < w and p < 2n/p"] += 1
                            notes.append(f"{path.name}: p={p} w={w} n={n} violates a quoted bound")
                # Theorem 5.10
                if math.gcd(n, w) == 1 and w > 1:
                    expA = math.lcm(p, expV)
                    ts = [t for t in range(1, expA) if math.gcd(t, p * w) == 1 and t % p == 1
                          and t % expV in powers_mod(p, expV) and in_M(t, n // p, expA)]
                    ts = [t for t in ts if t != 1]
                    sa = int(A.sum())
                    fixers = None
                    for t in ts:
                        hyp["5.10(a) multiplier"] += 1
                        At = mult(A, t)
                        cc = xcorr(At, A)
                        peak = int((A * A).sum())
                        gs = np.argwhere(cc == peak)
                        good = [g for g in gs if np.array_equal(np.roll(A, tuple(g), axis=tuple(range(A.ndim))), At)]
                        if not good:
                            bad["5.10(a) multiplier"] += 1
                    if ts and math.gcd(sa, w) == 1:
                        hyp["5.10(b) one translate"] += 1
                        okc = False
                        for cshift in itertools.product(*[range(m) for m in V]):
                            T = np.roll(A, (0,) + cshift, axis=tuple(range(A.ndim)))
                            if all(np.array_equal(mult(T, t), T) for t in ts):
                                okc = True
                                break
                        if not okc:
                            bad["5.10(b) one translate"] += 1

            # Section 6: cyclic quotients (pairwise coprime dims)
            nz = [d for d in qd if d > 1]
            if all(math.gcd(x, y) == 1 for x, y in itertools.combinations(nz, 2)) and n > 0:
                u = h
                y = to_cyclic(a)
                # Result 6.1 with Tan's F(u, n)
                if n > 1:
                    F0 = F_schmidt(u, n)
                    hyp["6.1 F-bound (Tan's F)"] += 1
                    if n * phi(F0) > c * c * F0 * F0:
                        bad["6.1 F-bound (Tan's F)"] += 1
                # Corollary 6.3
                Fs = chain_Fs(u, n)
                for F in Fs:
                    hyp["6.3 chain bound"] += 1
                    if phi(u) * n > u * F * c * c:
                        bad["6.3 chain bound"] += 1
                if n > 1:
                    hyp["6.3: Tan's F(u, n) is reached by a chain"] += 1
                    if F0 not in Fs:
                        bad["6.3: Tan's F(u, n) is reached by a chain"] += 1
                        if len(notes) < 40:
                            notes.append(f"{path.name}: u={u} n={n}: F(u,n)={F0}, chain F's={sorted(Fs)}")
                    if min(Fs) < F0:
                        hyp["6.3: a chain goes below Tan's F(u, n)"] += 1
                # the variant with 4 | d at p = 2 (not claimed by the paper)
                Fs4 = chain_Fs(u, n, four=True)
                for F in Fs4 - Fs:
                    hyp["variant 4 | d: extra F"] += 1
                    if phi(u) * n > u * F * c * c:
                        bad["variant 4 | d: extra F"] += 1
                        notes.append(f"{path.name}: u={u} n={n} c={c}: variant F={F} violates the bound")
                # Theorem 6.4
                if math.gcd(u, n) == 1:
                    for F in divisors(u):
                        d = u // F
                        if all(math.gcd(1 + F * j, u) == 1 and in_M(1 + F * j, n, u) for j in range(d)):
                            hyp["6.4 unramified descent"] += 1
                            if phi(u) * n > u * F * c * c:
                                bad["6.4 unramified descent"] += 1
                            # the sentence after the proof: every chain F is admitted
                    for F in Fs:
                        d = u // F
                        hyp["6.4 admits every chain F"] += 1
                        if not all(math.gcd(1 + F * j, u) == 1 and in_M(1 + F * j, n, u) for j in range(d)):
                            bad["6.4 admits every chain F"] += 1
                # Result 6.6
                if u > 2 and primes_of(u) == [u]:
                    p = u
                    for t in range(2, p):
                        if order(t, p) % 2 == 0:
                            continue
                        if not all(q == p or t in powers_mod(q, p) for q in pn):
                            continue
                        hyp["6.6 prime quotient"] += 1
                        if not any(np.array_equal(mult(np.roll(y, g), t), np.roll(y, g)) for g in range(p)):
                            bad["6.6 prime quotient"] += 1
                # Theorem 6.7
                pu = primes_of(u)
                if len(pu) == 2 and u == pu[0] * pu[1] and u % 2 == 1:
                    hyp["6.7 hypotheses on a stored set (n = p; must be 0)"] += int(n in pu)

    print(f"sets with v <= {max_v}: {nsets}")
    for key in sorted(hyp):
        print(f"{key:55s} hypotheses {hyp[key]:8d}  failures {bad[key]:4d}")
    for key in sorted(bad):
        if key not in hyp:
            print(f"{key:55s} failures {bad[key]}")
    for ln in notes:
        print("note:", ln)


if __name__ == "__main__":
    main()
