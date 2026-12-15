"""Shared helpers for stage-2 targets: invariant factors of a list of cyclic factors, SDS keys."""
import math


def prime_powers(m):
    out, p = [], 2
    while m > 1:
        if m % p == 0:
            q = 1
            while m % p == 0:
                m //= p
                q *= p
            out.append((p, q))
        p += 1
    return out


def invariant_factors(ms):
    """Invariant factors d1 | d2 | ... of the product of Z_m for m in ms (factors 1 dropped), ascending."""
    by_p = {}
    for m in ms:
        for p, q in prime_powers(m):
            by_p.setdefault(p, []).append(q)
    r = max((len(v) for v in by_p.values()), default=0)
    inv = [1] * r
    for p, qs in by_p.items():
        qs.sort(reverse=True)
        for i, q in enumerate(qs):
            inv[r - 1 - i] *= q
    return [d for d in inv if d > 1] or [1]


def key(v, k, lam, ms):
    assert math.prod(ms) == v
    return f"SDS({v},{k},{lam},[{','.join(map(str, ms))}])"
