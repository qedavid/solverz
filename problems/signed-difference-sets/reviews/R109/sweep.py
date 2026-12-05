"""Sweep all stored sets (objects/*.txt): for each prime p | n, p not | v, test whether p is a multiplier up to sign,
and compare with the SDS analogues of: Hall's first theorem (p > lam), the second multiplier theorem (n1 > lam),
McFarland/C9 (gcd(v,n)=1, n1 = n) and the pure group-ring branch (Result 2.7 of Gordon-Schmidt: gcd(v, M(n/n1)) = 1)."""
import glob, math, re, sys
import numpy as np
from functools import lru_cache

ROOT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"

def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def is_prime(n): return n > 1 and factor(n) == {n: 1}

def order(a, q):
    if a % q == 0: return None
    y, k = a % q, 1
    while y != 1: y = y * a % q; k += 1
    return k

def bad_mb(m, b, qs):
    """Smallest set (over prime choices) of primes q in qs dividing M(m, b) (Leung-Ma-Schmidt)."""
    if m == 1: return frozenset()
    best = None
    for p, e in factor(m).items():
        m2 = (m // p ** e) ** 2
        s = {q for q in qs if m % q == 0}
        s |= {q for q in qs if q != p and order(p, q) is not None and order(p, q) <= b}
        if m2 > 1:
            s |= bad_mb_c(m2, 2 * m2 - 2, qs)
        if best is None or len(s) < len(best): best = frozenset(s)
    return best

@lru_cache(None)
def bad_mb_c(m, b, qs): return bad_mb(m, b, qs)

def bad_M(m, qs):
    s = set(bad_mb_c(m, 2 * m - 2, qs))
    if m > 1 and is_prime(4 * m - 1) and (4 * m - 1) in qs: s.add(4 * m - 1)
    return s

def powers(p, e):
    s, y = set(), 1 % e
    for _ in range(e + 1): s.add(y); y = y * p % e
    return s

def self_conj(u, e):
    w = e
    while w % u == 0: w //= u
    return w == 1 or (-1) % w in powers(u, w)

def load(path):
    lines = open(path).read().split("\n")
    hdr = lines[0]
    mods = [int(x) for x in hdr.split()[0][1:].split("xC")]
    v, k, lam = map(int, re.search(r"\((\d+),(\d+),(-?\d+)\)", hdr).groups())
    assert math.prod(mods) == v
    D = np.zeros(mods, dtype=np.int8)
    for ln in lines[1:]:
        if not ln.strip(): continue
        *c, s = ln.split()
        D[tuple(int(x) for x in c)] = 1 if s == "+" else -1
    return mods, v, k, lam, D

def check_sds(D, k, lam):
    F = np.fft.fftn(D.astype(float))
    ac = np.rint(np.real(np.fft.ifftn(F * np.conj(F)))).astype(np.int64)
    flat = ac.ravel()
    return int(np.count_nonzero(D)) == k and flat[0] == k and np.all(flat[1:] == lam)

def is_mult(D, t):
    """exists eps, g with D(x) = eps D(t x - g): compare D^(t)(y) = D(t^-1 y) with translates via FFT correlation."""
    mods = D.shape
    idx = np.indices(mods).reshape(len(mods), -1).T
    Dt = np.zeros_like(D)
    tx = tuple(((t * idx[:, i]) % mods[i]) for i in range(len(mods)))
    Dt[tx] = D.reshape(-1)  # Dt(t x) = D(x)
    corr = np.rint(np.real(np.fft.ifftn(np.fft.fftn(Dt.astype(float)) * np.conj(np.fft.fftn(D.astype(float)))))).astype(np.int64)
    k = int(np.count_nonzero(D))
    return bool(np.any(np.abs(corr) == k))  # |<Dt, D shifted>| = k iff Dt = +-(translate of D)

def main():
    rows, fails = [], {"hall": [], "second": [], "mcf": [], "pure": [], "conj": []}
    tested = {"hall": 0, "second": 0, "mcf": 0, "pure": 0, "conj": 0}
    for path in sorted(glob.glob(ROOT + "/objects/O*.txt")):
        mods, v, k, lam, D = load(path)
        if not check_sds(D, k, lam):
            print("not SDS", path); continue
        n = k - lam
        if n <= 0: continue
        e = math.lcm(*mods); qs = tuple(sorted(factor(v)))
        name = path.split("/")[-1].split("\\")[-1][:-4]
        for p in factor(n):
            if v % p == 0 or p % e == 1: continue
            m = is_mult(D, p)
            tag = f"{name} C{'xC'.join(map(str, mods))} ({v},{k},{lam}) p={p}"
            tested["conj"] += 1
            if not m: fails["conj"].append(tag)
            if p > lam:
                tested["hall"] += 1
                if not m: fails["hall"].append(tag)
            # n1 | n prime to v whose every prime u has p = u^f mod e or u self-conjugate mod e
            ok_primes = [u for u in factor(n) if v % u and (p % e in powers(u, e) or self_conj(u, e))]
            n1s = [d for d in range(2, n + 1) if n % d == 0 and math.gcd(d, v) == 1 and all(u in ok_primes for u in factor(d))]
            if any(d > lam for d in n1s):
                tested["second"] += 1
                if not m: fails["second"].append(tag + f" n1={[d for d in n1s if d > lam]}")
            if math.gcd(v, n) == 1 and n in n1s:
                tested["mcf"] += 1
                if not m: fails["mcf"].append(tag)
            pure = [d for d in n1s if not bad_M(n // d, qs)]
            if pure and not (math.gcd(v, n) == 1 and n in n1s):
                print("pure beyond C9:", tag, "n1 =", pure, "multiplier:", m)
            if pure:
                tested["pure"] += 1
                if not m: fails["pure"].append(tag + f" n1={pure}")
    for key in tested:
        print(f"{key}: tested {tested[key]}, failures {len(fails[key])}")
        for f in fails[key][:40]: print("   ", f)

main()
