"""Positive control for the C20 search: O130 (C4 x C20, (80,50,14)) and O215 (C2 x C80, (160,40,4)) contracted onto C20
by the projection to the C20 factor (resp. mod 20); the search must find the true Y."""
import math, sys, time
from h6search import search
from objects_p2 import parse
WT = sys.argv[1]
for name, proj in (("O130", lambda x: x[1] % 20), ("O215", lambda x: x[1] % 20)):
    ms, v, k, lam, D = parse(f"{WT}/objects/{name}.txt")
    c = v // 20
    Y = [0] * 20
    for x, sg in D.items():
        Y[proj(x)] += sg
    s = sum(Y)
    Q, t = k + lam * (c - 1), lam * c
    assert sum(y * y for y in Y) == Q and all(sum(Y[i] * Y[(i + g) % 20] for i in range(20)) == t for g in range(1, 20))
    t0 = time.time()
    try:
        cnt, nodes, found = search([20], c, Q, t, abs(s), k, 1, cap=2 * 10**7, keep=10**6)
        print(name, "Y", Y, "vectors", cnt, "nodes", nodes, "trueY found", Y in found or [-y for y in Y] in found, round(time.time() - t0, 1), flush=True)
    except RuntimeError:
        print(name, "CAP", round(time.time() - t0, 1), flush=True)
