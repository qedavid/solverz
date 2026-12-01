"""exact_short_vectors (E34) against brute force on Ramanujan Gram matrices and random PD integer matrices."""
import os, sys, itertools, random, math
import numpy as np
sys.path.insert(0, os.path.abspath("../../experiments/E34"))
import xlists as XL
J = XL.J
def brute(G, B):
    Gi = np.linalg.inv(np.array(G, dtype=float)); d = len(G)
    R = [int(math.isqrt(int(B * Gi[i][i] * 1.01) + 1)) + 1 for i in range(d)]
    out = []
    for r in itertools.product(*[range(-x, x + 1) for x in R]):
        if sum(r[i] * G[i][j] * r[j] for i in range(d) for j in range(d)) <= B: out.append(tuple(r))
    return sorted(out)
bad = 0; n = 0
cases = [(u, B) for u, B in [(3, 30), (4, 40), (5, 24), (8, 24), (9, 18), (12, 20), (7, 18), (10, 20), (16, 16), (15, 16), (20, 12)]]
for u, B in cases:
    d = J.phi(u); G = [[J.ramanujan(u, i - j) for j in range(d)] for i in range(d)]
    a = sorted(XL.exact_short_vectors(G, B, 10**7)); b = brute(G, B); n += 1
    ok = a == b; bad += not ok
    print(f"u={u} d={d} B={B}: exact {len(a)} brute {len(b)} {'OK' if ok else 'DIFFER'}", flush=True)
random.seed(1)
for trial in range(25):
    d = random.randint(2, 5)
    A = [[random.randint(-3, 3) for _ in range(d)] for _ in range(d)]
    G = (np.array(A) @ np.array(A).T + np.eye(d, dtype=int)).astype(int).tolist()
    B = random.randint(5, 40)
    a = sorted(XL.exact_short_vectors(G, B, 10**7)); b = brute(G, B); n += 1
    ok = a == b; bad += not ok
    if not ok: print("DIFFER", G, B, len(a), len(b))
print(f"{n} instances, {bad} differ")
