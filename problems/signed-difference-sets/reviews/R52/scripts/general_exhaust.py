"""Independent orbit exhaust for SDS (v, k, lam) on Z_v, any v with gcd(v, n) = 1 (exploration).

As orbit_exhaust.py (C9: an M-fixed translate exists; enumerate orbit vectors with |supp| = k, sum = +s; test
|E^(chi)|^2 = n on one character per nontrivial M-orbit of characters; exact autocorrelation for survivors), but orbits
of different sizes: per plan (plus/minus counts per size class) the classes are combined by a Cartesian product of all
but the largest list and a chunked broadcast against the largest, filtering on one character first.
Usage: python general_exhaust.py v k lam [count]
"""
import itertools, math, sys
import numpy as np


def primes_of(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def setup(v, k, lam):
    n = k - lam
    s = math.isqrt(n + lam * v)
    assert s * s == n + lam * v and math.gcd(v, n) == 1
    M = {t for t in range(1, v) if math.gcd(t, v) == 1}
    for p in primes_of(n):
        H, x = set(), 1
        while True:
            H.add(x)
            x = x * p % v
            if x == 1:
                break
        M &= H
    seen, orbits = set(), []
    for y in range(v):
        if y not in seen:
            O = sorted({y * t % v for t in M})
            seen |= set(O)
            orbits.append(O)
    return n, s, sorted(M), orbits


def class_plans(cls, k, s):
    """cls: list of (size, [orbit ids]); yields per-class (p, m) tuples with the totals k and s."""
    out = []

    def rec(i, kk, ss, acc):
        if i == len(cls):
            if kk == k and ss == s:
                out.append(list(acc))
            return
        size, ids = cls[i]
        rest = sum(sz * len(ii) for sz, ii in cls[i + 1:])
        for p in range(len(ids) + 1):
            for m in range(len(ids) - p + 1):
                k2 = kk + size * (p + m)
                if k2 > k:
                    break
                if k2 + rest < k:
                    continue
                acc.append((p, m))
                rec(i + 1, k2, ss + size * (p - m), acc)
                acc.pop()

    rec(0, 0, 0, [])
    return out


def choices(ids, p, m):
    for plus in itertools.combinations(ids, p):
        rest = [x for x in ids if x not in plus]
        for minus in itertools.combinations(rest, m):
            yield plus, minus


def run(v, k, lam, count_only=False, chunk=4_000_000):
    n, s, M, orbits = setup(v, k, lam)
    R = len(orbits)
    sizes = {}
    for c, O in enumerate(orbits):
        sizes.setdefault(len(O), []).append(c)
    cls = []
    for sz, ids in sorted(sizes.items()):  # split big classes so that each list stays small
        parts = max(1, math.ceil(len(ids) / 12))
        step = math.ceil(len(ids) / parts)
        cls += [(sz, ids[i:i + step]) for i in range(0, len(ids), step)]
    plans = class_plans(cls, k, s)
    total = sum(math.prod(math.comb(len(ids), p) * math.comb(len(ids) - p, m) for (sz, ids), (p, m) in zip(cls, pl))
                for pl in plans)
    print("(%d,%d,%d) n=%d s=%d |M|=%d orbits=%d classes=%s plans=%d candidates=%d" % (
        v, k, lam, n, s, len(M), R, [(sz, len(ids)) for sz, ids in cls], len(plans), total), flush=True)
    if count_only:
        return None
    w = np.exp(2j * np.pi / v)
    freqs = [O[0] for O in orbits if O[0] != 0]
    H = np.array([[sum(w ** (j * y % v) for y in O) for O in orbits] for j in freqs])  # (F, R)
    f0 = int(np.argmax([len(O) for O in orbits[1:]]))  # filter on a character of a largest orbit
    tol = 1e-6 * n + 1e-6
    tested, found = 0, []
    for pl in plans:
        lists = []
        for (sz, ids), (p, m) in zip(cls, pl):
            ch = list(choices(ids, p, m))
            val = np.array([sum(H[f0, c] for c in pl_) - sum(H[f0, c] for c in mi) for pl_, mi in ch], dtype=complex)
            lists.append((ch, val))
        lists.sort(key=lambda x: len(x[0]))
        big_ch, big_val = lists[-1]
        small = lists[:-1]
        nsmall = math.prod(len(c) for c, _ in small)
        assert nsmall <= 5_000_000, nsmall
        if small:
            prod_idx = np.array(list(itertools.product(*[range(len(c)) for c, _ in small])), dtype=np.int64).reshape(-1, len(small))
            sval = np.zeros(len(prod_idx), dtype=complex)
            for t, (_, val) in enumerate(small):
                sval += val[prod_idx[:, t]]
        else:
            prod_idx = np.zeros((1, 0), dtype=np.int64)
            sval = np.zeros(1, dtype=complex)
        step = max(1, chunk // max(1, len(big_val)))
        for a0 in range(0, len(sval), step):
            tot = sval[a0:a0 + step, None] + big_val[None, :]
            tested += tot.size
            ia, ib = np.nonzero(np.abs(np.abs(tot) ** 2 - n) < tol)
            for x, y in zip(ia, ib):
                b = [0] * R
                for t, (ch, _) in enumerate(small):
                    pl_, mi = ch[prod_idx[a0 + x, t]]
                    for c in pl_:
                        b[c] = 1
                    for c in mi:
                        b[c] = -1
                pl_, mi = big_ch[y]
                for c in pl_:
                    b[c] = 1
                for c in mi:
                    b[c] = -1
                if np.all(np.abs(np.abs(H @ np.array(b, dtype=float)) ** 2 - n) < tol):
                    found.append(b)
    exact = 0
    for b in found:
        E = [0] * v
        for c, O in enumerate(orbits):
            for y in O:
                E[y] = b[c]
        if sum(1 for x in E if x) == k and sum(E) == s and all(
                sum(E[x] * E[(x + g) % v] for x in range(v)) == lam for g in range(1, v)):
            exact += 1
    print("  tested=%d (= candidates: %s) float survivors=%d exact SDS=%d" % (tested, tested == total, len(found), exact), flush=True)
    return exact


if __name__ == "__main__":
    v, k, lam = map(int, sys.argv[1:4])
    run(v, k, lam, count_only=len(sys.argv) > 4)
