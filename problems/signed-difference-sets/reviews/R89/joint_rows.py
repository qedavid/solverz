import sys, math
from joint import *
def rigid_cases(p, m, N, k, lam):
    v = p * p * N; s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1)
    C = k + lam * (p - 1) - (k + lam * (p * p - 1)) // p; assert (k + lam * (p * p - 1)) % p == 0
    out = []
    for t in (s, -s):
        for e0 in (1, -1):
            num = t - e0 * p * m
            if num % (p * N): continue
            d0 = num // (p * N); out.append((t, C, [d0 + e0 * m] + [d0] * (N - 1)))
    return out
for (k, lam, name) in [(169, 69, "N12632/N12633"), (105, 5, "O290 row (225,105,5)")]:
    for t, C, Delta in rigid_cases(5, 2, 9, k, lam):
        no, sols, nodes, cut = joint(5, 2, C, t, Delta, 0, cap=5*10**6, want=200)
        print(name, "t", t, "C", C, "Delta", Delta, "options", no, "solutions", len(sols), "nodes", nodes, "CUT" if cut else "", flush=True)
