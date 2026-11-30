"""Shared inputs for A9: the open cases after the census sieve and their structural parameters (no search)."""
import csv
import itertools
import math
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
PROB = os.path.abspath(os.path.join(HERE, "..", "..", "..", ".."))  # the problem folder
MAIN = "F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
OPEN_TSV = os.path.join(HERE, "..", "census", "open.tsv")


def factorint(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def cyclic_subgroup(p, m):
    """<p> in (Z/m)^*."""
    s, x = {1 % m}, p % m
    while x not in s:
        s.add(x)
        x = x * p % m
    return s


def self_conjugate(p, w):
    """p self-conjugate mod w: p^j = -1 mod the p-free part w' of w (w' <= 2 counts as yes)."""
    wp = w
    while wp % p == 0:
        wp //= p
    if wp <= 2:
        return True
    return (wp - 1) in cyclic_subgroup(p, wp)


def sylow(ms):
    """invariant factors -> {p: exponents of the cyclic factors of the Sylow p-subgroup, descending}."""
    s = {}
    for f in ms:
        for p, e in factorint(f).items():
            s.setdefault(p, []).append(e)
    return {p: sorted(es, reverse=True) for p, es in s.items()}


def orbit_count(ms, mults):
    """Number of orbits of the multiplier group (as integers acting by x -> t x) on G = prod Z_m."""
    if len(mults) <= 1:
        return math.prod(ms)
    seen, r = set(), 0
    for e in itertools.product(*[range(f) for f in ms]):
        if e in seen:
            continue
        r += 1
        for t in mults:
            seen.add(tuple(t * a % f for a, f in zip(e, ms)))
    return r


def open_rows():
    """The open cases as the sieve leaves them (papers/P2/data/census/open.tsv, written by sieve.py)."""
    out = []
    for r in csv.DictReader(open(OPEN_TSV, encoding="utf-8"), delimiter="\t"):
        m = KEY.fullmatch(r["key"])
        v, k, lam = int(m[1]), int(m[2]), int(m[3])
        out.append(dict(id=r["id"], key=r["key"], v=v, k=k, lam=lam, ms=[int(x) for x in m[4].split(",")]))
    return out


def params(r):
    """Structural parameters of one row (dict from open_rows), added in place."""
    v, n, ms = r["v"], r["k"] - r["lam"], r["ms"]
    expG = ms[-1]
    pn = factorint(n)
    r.update(n=n, expG=expG, cyclic=len(ms) == 1, g=math.gcd(v, n), pn=pn, syl=sylow(ms),
             nsq=math.isqrt(n) ** 2 == n)
    ws = [w for w in divisors(expG) if w > 2]
    # primes of n prime to v that are self-conjugate mod some w > 2 dividing exp G, with the smallest such w
    sc = {}
    for p in pn:
        if v % p:
            hit = [w for w in ws if self_conjugate(p, w)]
            if hit:
                sc[p] = min(hit)
    r["sc"] = sc
    r["sc_odd"] = [p for p in sc if pn[p] % 2]  # would contradict |chi(D)|^2 = n (C5): expected empty
    if r["g"] == 1:
        M = set.intersection(*[cyclic_subgroup(p, expG) for p in pn]) if expG > 2 else {1}
        r["M"] = sorted(M)
        r["Mord"] = len(M)
        r["orbits"] = orbit_count(ms, sorted(M))
    else:
        P = sorted(p for p in pn if v % p == 0)
        nU = math.prod(p ** pn[p] for p in P)
        U = {p: r["syl"][p] for p in P}
        expV = math.prod(p ** max(es) for p, es in r["syl"].items() if p not in P)
        r.update(P=P, nU=nU, nV=n // nU, U=U, ordU=math.prod(p ** e for p in P for e in U[p]), expV=expV)
        # C9's group on the quotient V = G / U (n_V and the U-primes do not obstruct: gcd(|V|, n) = 1)
        MV = set.intersection(*[cyclic_subgroup(p, expV) for p in pn]) if expV > 2 else {1}
        r["MVord"] = len(MV)
    return r


def read_tsv(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        return list(csv.DictReader(f, delimiter="\t"))
