"""N630 = SDS(63,40,12) on Z3 x Z21 = Z3^2 x Z7. Pairs (K1 order 3, K2 = Z7): H2 = Z3^2 (c = 7), H12 = Z3^2/K1.
Find valid vectors on Z3^2 (c = 7) and list their contractions along each of the 4 lines; the Z21 side (cyclic,
c = 3) has Z3 contractions = all 6 permutations of (6,10,12) (pair_n631b.py: translation + negation)."""
import itertools, math
v, k, lam = 63, 40, 12; c = 7; s = 28
G = list(itertools.product(range(3), repeat=2))
def ok(a):
    if sum(a.values()) != s or sum(x*x for x in a.values()) != k + lam*(c-1): return False
    t = sum(abs(x) for x in a.values())
    if t > k or (k-t) % 2: return False
    return all(sum(a[g]*a[((g[0]+d[0]) % 3, (g[1]+d[1]) % 3)] for g in G) == lam*c for d in G if d != (0, 0))
# fibres of the first coordinate: rows must contract to a valid z on Z3 = (6,10,12) up to order
Z = set(itertools.permutations((6, 10, 12)))
tr = [t for t in itertools.product(range(-7, 8), repeat=3)]
found = []
for z in [(6, 10, 12)]:
    R = [[t for t in tr if sum(t) == z[i]] for i in range(3)]
    for r0 in R[0]:
        for r1 in R[1]:
            q = sum(x*x for x in r0 + r1)
            if q > 112: continue
            for r2 in R[2]:
                if q + sum(x*x for x in r2) != 112: continue
                a = {(i, j): (r0, r1, r2)[i][j] for i in range(3) for j in range(3)}
                if ok(a): found.append(a)
        if len(found) > 3: break
print("valid on Z3^2 (c=7) with row sums (6,10,12):", len(found))
a = found[0]; print(a)
for u in [(1, 0), (0, 1), (1, 1), (1, 2)]:
    # contraction to Z3^2/<u>: coset index via a linear form killing u
    f = (u[1], (-u[0]) % 3)
    zc = [0, 0, 0]
    for g, x in a.items(): zc[(f[0]*g[0] + f[1]*g[1]) % 3] += x
    print("line", u, "contraction", zc, "in Z21-side set:", tuple(zc) in Z)
