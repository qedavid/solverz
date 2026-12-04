"""Angle 3 controls: (a) exists rows with gcd(v,n)=1, >=2 primes in n: exhaust*/C66* must not kill;
(b) every stored object of such parameters: the centroid-0 translate of the sign with sum +s is
fixed by every t in M*; (c) teeth: units outside M* must fail on that translate."""
import glob, re, math, collections, sys
from common import load, factor, Grp, units, PROB
from a3 import mstar
from a3b import exhaust, c66

VMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 700
rows = [r for r in load(("exists",)) if r["n"] > 0 and math.gcd(r["v"], r["n"]) == 1
        and len(factor(r["n"])) >= 2 and r["v"] <= VMAX]
print("exists rows:", len(rows))
gainkeys = {}
for r in rows:
    G = Grp(r["inv"])
    res = mstar(r, G)
    if res is None:
        continue
    M, star, s, info = res
    if len(star) <= len(M):
        continue
    ex = exhaust(G, star, r["k"], r["lam"]) if len(G.orbits(star)) <= 15 else ("skip", None)
    c = c66(G, star, r["k"], r["lam"], s)
    print("exists", r["id"], r["v"], r["k"], r["lam"], r["inv"], "M", len(M), "M*", len(star), "exhaust*", ex, "c66*", c,
          "KILLED-CONTROL" if (c or ex[0] == 0) else "", flush=True)
    gainkeys[(r["v"], r["k"], r["lam"], tuple(r["inv"]))] = (star, M, s)
stat = collections.Counter()
for path in sorted(glob.glob(str(PROB / "objects" / "O*.txt"))):
    lines = open(path, encoding="utf-8").read().split("\n")
    m = re.match(r"\s*([C\dx]+)\s+\((\d+),\s*(\d+),\s*(-?\d+)\)", lines[0])
    if not m:
        continue
    ds = [int(x) for x in re.findall(r"\d+", m[1])]
    v, k, lam = int(m[2]), int(m[3]), int(m[4])
    n = k - lam
    if math.prod(ds) != v or n <= 0 or math.gcd(v, n) != 1 or len(factor(n)) < 2 or v > VMAX:
        continue
    row = dict(v=v, k=k, lam=lam, n=n, inv=ds)
    G = Grp(ds)
    res = mstar(row, G)
    if res is None:
        continue
    M, star, s, info = res
    D = [0] * G.v
    for ln in lines[1:]:
        p = ln.split()
        if len(p) == len(ds) + 1 and p[-1] in "+-":
            D[G.idx[tuple(int(x) for x in p[:-1])]] = 1 if p[-1] == "+" else -1
    if sum(map(abs, D)) != k:
        continue
    if sum(D) < 0:
        D = [-x for x in D]
    assert sum(D) == s, (path, sum(D), s)
    cen = [sum(D[i] * G.elts[i][j] for i in range(G.v)) % ds[j] for j in range(len(ds))]
    sinv = pow(s, -1, G.e)
    sh = G.idx[tuple((-sinv * c) % d for c, d in zip(cen, ds))]   # D'(x) = D(x - sh)... translate by sh
    Dp = [D[G.add(i, G.idx[tuple((-a) % d for a, d in zip(G.elts[sh], ds))])] for i in range(G.v)]
    assert all(sum(Dp[i] * G.elts[i][j] for i in range(G.v)) % ds[j] == 0 for j in range(len(ds)))
    fixed = all(all(Dp[G.mul(t, i)] == Dp[i] for i in range(G.v)) for t in star)
    outside = [t for t in units(G.e) if t not in star]
    teeth = sum(1 for t in outside if all(Dp[G.mul(t, i)] == Dp[i] for i in range(G.v)))
    stat[(len(star) > len(M), fixed)] += 1
    print(path.split("\\")[-1].split("/")[-1], ds, (v, k, lam), "M", len(M), "M*", len(star),
          "fixed" if fixed else "VIOLATION", "outside-units-also-fixing", teeth, "of", len(outside), flush=True)
print("objects (gain, fixed):", dict(stat))
