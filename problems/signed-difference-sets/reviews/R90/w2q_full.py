"""W2Q full chain on real and integer objects.
(1) stored objects: every odd coordinate quotient in W2Q's scope: some translate of F fixed by 2, parity pattern, (a)-(c).
(2) all integer vectors on Z_7 with entries in [-4, 4] (not only 2-fixed): in scope (n = 2 mod 4, gcd(7,n) = 1, C25
    multiplier hypothesis for t = 2) => some translate fixed by 2 (C25) and the parity pattern.
(3) every SDS on Z_14 (3^14 sign vectors) with n = 2 mod 4: contraction to Z_7 (c = 2), the same checks.
(4) negative control: vectors with n = 0 (mod 4) or odd n violate the parity pattern somewhere."""
import itertools, math
import numpy as np
from ucom import *


def hyp(h, e, n):
    return n % 4 == 2 and math.gcd(h, n) == 1 and all(
        q == 2 or in_cyclic_group(2, q, e) or (selfconj(q, e) and a % 2 == 0) for q, a in factor(abs(n)).items())


def check_F(F, ds, k, v, lam):
    """F dict on prod Z_ds; returns (fixed_translate_found, parity_ok, abc_ok)."""
    els = elements(ds); h = len(els); c = v // h
    def add(x, y): return tuple((a + b) % d for a, b, d in zip(x, y, ds))
    def dbl(x): return tuple(2 * a % d for a, d in zip(x, ds))
    def neg(x): return tuple((-a) % d for a, d in zip(x, ds))
    fixed = None
    for b in els:
        if all(F.get(add(dbl(x), b), 0) == F.get(add(x, b), 0) for x in els):
            fixed = b; break
    if fixed is None:
        return (False, None, None)
    G = {x: F.get(add(x, fixed), 0) for x in els}
    z = tuple(0 for _ in ds)
    par = all((G[x] + G[neg(x)]) % 2 == 1 for x in els if x != z)
    d = (k + (h - 1) // 2) % 2; w = (h - 1) // 2 + d
    Q = sum(y * y for y in G.values()); nodd = sum(y % 2 for y in G.values())
    abc = (nodd == w and w <= Q and (Q - w) % 4 == 0 and w <= k and (c % 2 == 0 or v - k >= (h + 1) // 2 - d))
    return (True, par, abc)


if __name__ == "__main__":
    # (1) stored objects
    tot = bad = 0; used = set()
    for name, (ms, v, k, lam, D) in objects():
        n = k - lam
        if n % 4 != 2 or len(D) != k:
            continue
        for ds, inv in coord_quotients([qfree(m, 2) for m in ms]):
            h = math.prod(inv)
            if h < 3 or not hyp(h, inv[-1], n):
                continue
            F = contract(D, ds)
            r = check_F(F, ds, k, v, lam); tot += 1; used.add(name)
            bad += r != (True, True, True)
            print("object", name, (v, k, lam), ms, "H", inv, "c", v // h, r)
    print("(1) stored: objects", len(used), "quotients", tot, "failures", bad)
    # (2) Z_7 all vectors in [-4,4]
    h = 7; B = 4; base = 2 * B + 1; total = base ** h
    pw = base ** np.arange(h, dtype=np.int64)
    scope = bad = negpar = negtot = 0
    for start in range(0, total, 500000):
        I = np.arange(start, min(total, start + 500000), dtype=np.int64)
        A = (I[:, None] // pw[None, :]) % base - B
        C = np.stack([(A * np.roll(A, -g, axis=1)).sum(axis=1) for g in range(h)], axis=1)
        flat = (C[:, 1:] == C[:, 1:2]).all(axis=1)
        nn = C[:, 0] - C[:, 1]
        for a, n in zip(A[flat], nn[flat]):
            n = int(n)
            if n <= 0:
                continue
            if hyp(7, 7, n):
                scope += 1
                F = {(i,): int(a[i]) for i in range(7)}
                r = check_F(F, (7,), 0, 7, 0)
                bad += not (r[0] and r[1])
            elif n % 4 != 2 and negtot < 20000:
                negtot += 1
                F = {(i,): int(a[i]) for i in range(7)}
                # parity pattern at the best translate
                ok = any(all((F[((b + x) % 7,)] + F[((b - x) % 7,)]) % 2 == 1 for x in range(1, 7)) for b in range(7))
                negpar += not ok
    print("(2) Z_7 box 4: vectors in scope", scope, "failures (no fixed translate or parity)", bad,
          "| negative control: n != 2 mod 4 flat vectors", negtot, "with no parity-pattern translate", negpar)
    # (3) all SDS on Z_14
    h = 14; total = 3 ** h; pw = 3 ** np.arange(h, dtype=np.int64)
    found = {}; bad = 0
    for start in range(0, total, 500000):
        I = np.arange(start, min(total, start + 500000), dtype=np.int64)
        A = (I[:, None] // pw[None, :]) % 3 - 1
        C = np.stack([(A * np.roll(A, -g, axis=1)).sum(axis=1) for g in range(h)], axis=1)
        flat = (C[:, 1:] == C[:, 1:2]).all(axis=1)
        for a, row in zip(A[flat], C[flat]):
            k = int(row[0]); lam = int(row[1]); n = k - lam
            if n % 4 != 2 or not hyp(7, 7, n):
                continue
            D = {(i,): int(a[i]) for i in range(14) if a[i]}
            F = contract(D, (7,))
            r = check_F(F, (7,), k, 14, lam)
            found[(k, lam)] = found.get((k, lam), 0) + 1
            bad += r != (True, True, True)
    print("(3) Z_14: SDS in scope by (k, lam):", found, "failures", bad)
