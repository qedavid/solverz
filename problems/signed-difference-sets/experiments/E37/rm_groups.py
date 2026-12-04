"""R5 refuter: independent recomputation of RM's multiplier group M* and a fixed-translate subgroup T = Hall_{v'}(M*) <t>.
Writes one line per row for exh.rs: id v k lam ms gens.  Usage: python rm_groups.py ID[,ID...] > rows.txt"""
import sys, math, csv, re, itertools
from functools import reduce
from pathlib import Path
WT = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else Path(__file__).resolve().parents[2]
rows = {r["id"]: r for r in csv.DictReader(open(WT / "instances.csv", encoding="utf-8"))}

def primes_of(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0: out[d] = out.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

def strip(e, q):
    while e % q == 0: e //= q
    return e

def cyc(q, m):  # <q> in (Z/m)*
    S, x = set(), 1 % m
    while x not in S: S.add(x); x = x * q % m
    return S

def gen_closure(gs, e):
    S = {1 % e}; fr = [1 % e]
    while fr:
        a = fr.pop()
        for g in gs:
            b = a * g % e
            if b not in S: S.add(b); fr.append(b)
    return S

def order(t, e):
    o, x = 1, t % e
    while x != 1 % e: x = x * t % e; o += 1
    return o

def orbit_count(ms, S):
    elems = list(itertools.product(*[range(m) for m in ms]))
    seen, c = set(), 0
    for x in elems:
        if x in seen: continue
        c += 1
        for t in S: seen.add(tuple(t * a % m for a, m in zip(x, ms)))
    return c

def analyse(rid):
    key = rows[rid]["key"]
    m = re.fullmatch(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", key)
    v, k, lam = int(m[1]), int(m[2]), int(m[3]); ms = [int(x) for x in m[4].split(",")]
    n = k - lam; s2 = n + lam * v; s = math.isqrt(s2); assert s * s == s2, key
    mu = v - 2 * s + lam; e = reduce(math.lcm, ms)
    assert (k - s) % 2 == 0, ("parity", key)
    pf = primes_of(n); U = [t for t in range(1, e + 1) if math.gcd(t, e) == 1]
    union, used = set(), []
    for r in range(1, len(pf) + 1):
        for Q in itertools.combinations(sorted(pf), r):
            nQ = math.prod(q ** pf[q] for q in Q); n1 = nQ // math.gcd(nQ, v)
            if n1 <= mu: continue
            MQ = [t for t in U if all(strip(e, q) == 1 or (t % strip(e, q)) in cyc(q, strip(e, q)) for q in Q)]
            union |= set(t % e for t in MQ); used.append((Q, n1))
    Mstar = gen_closure(sorted(union), e) if union else {1 % e}
    hall = {t for t in Mstar if math.gcd(order(t, e), v) == 1}
    best = None
    for t in sorted(Mstar):
        S = gen_closure(sorted(hall | {t}), e)
        oc = orbit_count(ms, S)
        if best is None or oc < best[0]: best = (oc, sorted(S))
    return dict(id=rid, key=key, v=v, k=k, lam=lam, ms=ms, n=n, s=s, mu=mu, e=e, used=used,
                Mstar=len(Mstar), hall=len(hall), S=best[1], orbits=best[0])

if __name__ == "__main__":
    for rid in sys.argv[1].split(","):
        a = analyse(rid)
        print(a["id"], a["v"], a["k"], a["lam"], ",".join(map(str, a["ms"])), ",".join(map(str, a["S"])))
        print(f"# {a['key']} n={a['n']} s={a['s']} mu={a['mu']} Q:n1={a['used']} |M*|={a['Mstar']} |hall|={a['hall']} |S|={len(a['S'])} orbits={a['orbits']}", file=sys.stderr)
