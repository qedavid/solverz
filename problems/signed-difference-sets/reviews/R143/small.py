"""R143: exhaustive tests on small groups, for elements with integer coefficients (own code, numpy only).

For G = Z_m1 x ... x Z_mr and a coefficient range [-B, B], list every a in Z[G] with a a^(-1) = n + mu G, n != 0
(up to nothing: all of them), and test on each:
  Theorem 5.6   (slice congruences, all i, j, g, f = 0, 1, 2) for every prime p || n with p | v, p^2 not | v;
  Theorem 5.10  (a) and (b) for every t that satisfies its hypotheses;
  Corollary 5.7 and the two bounds quoted from 4ndrxxs (only for B = 1: signed difference sets);
  Lemma 6.2 / Theorem 6.4 (cyclic G, gcd(v, n) = 1, the contraction is a itself, c = B);
  Result 6.6    (G = Z_p);
  Theorem 6.7   (G = Z_pe: no a with n = p).
Usage: python small.py
"""
import itertools
import math
from collections import Counter

import numpy as np

from sweep import divisors, in_M, mult, order, phi, powers_mod, primes_of, split_p, xcorr


def elements(dims, B, batch=1 << 18):
    """All a with |chi(a)|^2 constant on the nontrivial characters, n != 0, as integer arrays."""
    v = int(np.prod(dims))
    vals = np.arange(-B, B + 1, dtype=np.int8)
    base = len(vals)
    total = base ** v
    out = []
    for start in range(0, total, batch):
        idx = np.arange(start, min(total, start + batch), dtype=np.int64)
        digs = np.empty((len(idx), v), dtype=np.int8)
        x = idx.copy()
        for j in range(v):
            digs[:, j] = vals[x % base]
            x //= base
        A = digs.reshape((len(idx),) + tuple(dims)).astype(np.float64)
        P = np.abs(np.fft.fftn(A, axes=tuple(range(1, 1 + len(dims))))) ** 2
        P = P.reshape(len(idx), v)[:, 1:]
        ok = (P.max(axis=1) - P.min(axis=1) < 1e-6) & (P.max(axis=1) > 0.5)
        for row in digs[ok]:
            out.append(row.astype(np.int64).reshape(dims))
    return out


def run(dims, B):
    v = int(np.prod(dims))
    hyp, bad = Counter(), Counter()
    params = Counter()
    els = elements(dims, B)
    for a in els:
        c = xcorr(a, a)
        zero = (0,) * a.ndim
        mu = int(c.flat[1])
        n = int(c[zero]) - mu
        want = np.full(a.shape, mu, dtype=np.int64)
        want[zero] = n + mu
        assert np.array_equal(c, want) and n != 0
        s = int(a.sum())
        params[(n, mu)] += 1
        expG = math.lcm(*dims)
        for p in primes_of(n):
            if n % (p * p) == 0 or v % p or v % (p * p) == 0:
                continue
            A = split_p(a, p)
            V = A.shape[1:]
            w = int(np.prod(V))
            expV = math.lcm(*V)
            z = A.reshape(p, -1).sum(axis=1)
            for f in range(3):
                Tw = np.stack([mult(A[j], p ** f) for j in range(p)]) if expV > 1 else A
                for i in range(p):
                    for j in range(p):
                        cc = xcorr(Tw[i], A[j])
                        hyp["5.6"] += 1
                        if np.any((w * cc - int(z[i]) * int(z[j])) % p):
                            bad["5.6"] += 1
            if w > 1:
                hyp[f"elements with p || n, p | v, w > 1 (p={p}, w={w})"] += 1
            if B == 1 and w > 1:
                hyp["quoted (4ndrxxs): p < w and p < 2n/p"] += 1
                if not (p < w and p * p < 2 * n):
                    bad["quoted (4ndrxxs): p < w and p < 2n/p"] += 1
                if 3 <= w <= p - 2:
                    bad["5.7"] += 1
            if math.gcd(n, w) == 1 and w > 1:
                ts = [t for t in range(2, math.lcm(p, expV)) if math.gcd(t, v) == 1 and t % p == 1
                      and t % expV in powers_mod(p, expV) and in_M(t, n // p, math.lcm(p, expV))]
                for t in ts:
                    hyp["5.10(a)"] += 1
                    At = mult(A, t)
                    if not any(np.array_equal(np.roll(A, g, axis=tuple(range(A.ndim))), At)
                               for g in itertools.product(*[range(m) for m in A.shape])):
                        bad["5.10(a)"] += 1
                if ts and math.gcd(s, w) == 1:
                    hyp["5.10(b)"] += 1
                    if not any(all(np.array_equal(mult(T, t), T) for t in ts)
                               for T in (np.roll(A, (0,) + g, axis=tuple(range(A.ndim)))
                                         for g in itertools.product(*[range(m) for m in V]))):
                        bad["5.10(b)"] += 1
        if len(dims) == 1:
            u = v
            if math.gcd(u, n) == 1:
                for F in divisors(u):
                    d = u // F
                    if all(math.gcd(1 + F * j, u) == 1 and in_M(1 + F * j, n, u) for j in range(d)):
                        hyp["6.4"] += 1
                        if phi(u) * n > u * F * B * B:
                            bad["6.4"] += 1
            if u > 2 and primes_of(u) == [u]:
                for t in range(2, u):
                    if order(t, u) % 2 == 0 or not all(q == u or t in powers_mod(q, u) for q in primes_of(n)):
                        continue
                    hyp["6.6"] += 1
                    if not any(np.array_equal(mult(np.roll(a, g), t), np.roll(a, g)) for g in range(u)):
                        bad["6.6"] += 1
            pu = primes_of(u)
            if len(pu) == 2 and u == pu[0] * pu[1] and u % 2 == 1 and n in pu:
                bad["6.7"] += 1
    print(f"G = {'x'.join('Z' + str(m) for m in dims)}, coefficients in [-{B}, {B}]: {len(els)} elements with "
          f"a a^(-1) = n + mu G, n != 0; (n, mu): {dict(sorted(params.items()))}")
    for key in sorted(set(hyp) | set(bad)):
        print(f"   {key:55s} hypotheses {hyp[key]:7d}  failures {bad[key]:3d}")


if __name__ == "__main__":
    for dims, B in [((6,), 4), ((2, 3), 4), ((10,), 2), ((12,), 1), ((3, 4), 1), ((2, 6), 1), ((3, 2, 2), 1),
                    ((14,), 1), ((15,), 1), ((5,), 6), ((7,), 3), ((3,), 9), ((9,), 2), ((11,), 1), ((13,), 1),
                    ((3, 5), 1)]:
        run(dims, B)
