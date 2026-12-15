"""Independent orbit exhaust for SDS (v, k, lam) on Z_v, v prime, gcd(v, n) = 1 (exploration).

C9 (verified): some translate E of an SDS is fixed by Gordon's group M = {t : t in <p> mod v for every prime p | n}.
On v prime the M-orbits are {0} and the cosets of M in Z_v^*. Enumerate every orbit vector b with |supp E| = k and
sum E = +-s, and test |E^(chi)|^2 = n at one character per nontrivial orbit (period matrix, float), then exactly
(integer autocorrelation) for survivors. No mod-q relations, no C24: independent of x_modq, E10 and the prototype.
Usage: python -I orbit_exhaust.py v k lam [count]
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


def group_M(v, n):
    M = set(range(1, v))
    for p in primes_of(n):
        H, x = set(), 1
        while True:
            H.add(x)
            x = x * p % v
            if x == 1:
                break
        M &= H
    return sorted(M)


def setup(v, k, lam):
    n = k - lam
    s2 = n + lam * v
    s = math.isqrt(s2)
    assert s * s == s2 and math.gcd(v, n) == 1 and all(v % p for p in range(2, math.isqrt(v) + 1))
    M = group_M(v, n)
    d = len(M)
    seen, orbits = set(), []
    for y in range(1, v):
        if y not in seen:
            O = sorted({y * t % v for t in M})
            seen |= set(O)
            orbits.append(O)
    return n, s, M, d, orbits


def plans(v, k, s, d, R):
    out = []
    for z in (-1, 0, 1):
        if (k - abs(z)) % d:
            continue
        m = (k - abs(z)) // d
        if m > R:
            continue
        for sg in (1,):  # E and -E are both SDS and both M-fixed: sum E = +s suffices
            if (sg * s - z) % d:
                continue
            diff = (sg * s - z) // d
            if (m + diff) % 2 or abs(diff) > m:
                continue
            P = (m + diff) // 2
            out.append((z, m, P, m - P))
    return out


def run(v, k, lam, count_only=False):
    n, s, M, d, orbits = setup(v, k, lam)
    R = len(orbits)
    pl = plans(v, k, s, d, R)
    total = sum(math.comb(R, m) * math.comb(m, mm) for (_, m, _, mm) in pl)
    print("(%d,%d,%d) n=%d s=%d |M|=%d orbits=1+%d plans=%s candidates=%d" % (v, k, lam, n, s, d, R, pl, total), flush=True)
    if count_only:
        return None
    w = np.exp(2j * np.pi / v)
    reps = [O[0] for O in orbits]
    H = np.array([[sum(w ** (j * y % v) for y in O) for O in orbits] for j in reps])  # (R freq, R orbits)
    found = []
    tested = 0
    tol = 1e-6 * n + 1e-6
    for (z, m, P, Mn) in pl:
        SP = []
        for neg in itertools.combinations(range(m), Mn):
            row = np.ones(m)
            row[list(neg)] = -1
            SP.append(row)
        SP = np.array(SP).T  # (m, nsp)
        chunk = max(1, int(2e6 // max(1, SP.shape[1] * R)))
        it = itertools.combinations(range(R), m)
        while True:
            sup = list(itertools.islice(it, chunk))
            if not sup:
                break
            sup = np.array(sup, dtype=np.int64)
            tested += sup.shape[0] * SP.shape[1]
            E0 = z + H[0, sup] @ SP  # first nontrivial character only: (Ns, nsp)
            cand = np.nonzero(np.abs(np.abs(E0) ** 2 - n) < tol)
            if len(cand[0]) == 0:
                continue
            bs = np.zeros((len(cand[0]), R))
            for t, (a, b) in enumerate(zip(*cand)):
                bs[t, sup[a]] = SP[:, b]
            Eall = z + bs @ H.T  # (cands, R)
            ok = np.all(np.abs(np.abs(Eall) ** 2 - n) < tol, axis=1)
            for t in np.nonzero(ok)[0]:
                a, b = cand[0][t], cand[1][t]
                bvec = [0] * R
                for i, c in enumerate(sup[a]):
                    bvec[c] = int(SP[i, b])
                found.append((z, bvec))
    exact = []
    for z, bvec in found:
        E = [0] * v
        E[0] = z
        for c, O in enumerate(orbits):
            for y in O:
                E[y] = bvec[c]
        good = sum(1 for x in E if x) == k and all(
            sum(E[x] * E[(x + g) % v] for x in range(v)) == lam for g in range(1, v))
        exact.append(good)
    print("  tested=%d (= candidates: %s) float survivors=%d exact SDS=%d" % (tested, tested == total, len(found), sum(exact)), flush=True)
    if found:
        print("  first:", found[0], flush=True)
    return sum(exact)


if __name__ == "__main__":
    v, k, lam = map(int, sys.argv[1:4])
    run(v, k, lam, count_only=len(sys.argv) > 4)
