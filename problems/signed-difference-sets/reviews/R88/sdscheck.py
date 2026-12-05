"""Refuter R4Q: own SDS checker. Usage: python sdscheck.py file d1,d2,... v k lam"""
import sys, itertools
f, ds, v, k, lam = sys.argv[1], [int(x) for x in sys.argv[2].split(",")], *map(int, sys.argv[3:6])
pts = {}
lines = open(f, encoding="utf-8").read().split("\n")
for ln in lines[1:]:
    t = ln.split()
    if not t: continue
    *c, sg = t
    c = tuple(int(x) for x in c); assert len(c) == len(ds) and all(0 <= a < d for a, d in zip(c, ds)), ln
    assert sg in "+-" and c not in pts, ln
    pts[c] = 1 if sg == "+" else -1
assert len(pts) == k, (len(pts), k)
vv = 1
for d in ds: vv *= d
assert vv == v
bad = 0
for g in itertools.product(*[range(d) for d in ds]):
    tot = sum(sv * pts.get(tuple((a + b) % d for a, b, d in zip(x, g, ds)), 0) for x, sv in pts.items())
    want = k if not any(g) else lam
    bad += tot != want
s = sum(pts.values())
print(f, "header:", lines[0].strip(), "k", len(pts), "sum", s, "s^2 check", s * s == k + lam * (v - 1), "bad shifts", bad, "PASS" if bad == 0 else "FAIL")
