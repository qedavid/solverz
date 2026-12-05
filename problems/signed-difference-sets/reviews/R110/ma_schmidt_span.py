"""Is the (9,8,-1) SDS D on Z3^2 in the Z-span of the cosets of the order-3 subgroups (Ma-Schmidt Lemma 3.2's
conclusion D = sum_U U X_U + K Y, with integer X_U, Y)? Exact integer test via Hermite normal form."""
from itertools import product
from fractions import Fraction
G = list(product(range(3), repeat=2)); idx = {g: i for i, g in enumerate(G)}
rows = [[-1, -1, 1], [-1, -1, 1], [1, 1, 0]]
D = [rows[x][y] for x, y in G]
gens = []
for u in [(1, 0), (0, 1), (1, 1), (1, 2)]:
    for x in G:
        v = [0]*9
        for t in range(3):
            v[idx[((x[0]+t*u[0]) % 3, (x[1]+t*u[1]) % 3)]] = 1
        if v not in gens: gens.append(v)
gens.append([1]*9)  # K Y with K = G
def hnf(M):
    M = [r[:] for r in M]; out = []; col = 0; ncol = len(M[0])
    while M and col < ncol:
        nz = [r for r in M if r[col] != 0]
        if not nz: col += 1; continue
        while len([r for r in M if r[col] != 0]) > 1:
            nz = sorted([r for r in M if r[col] != 0], key=lambda r: abs(r[col]))
            piv = nz[0]
            for r in nz[1:]:
                q = r[col] // piv[col]
                for j in range(ncol): r[j] -= q*piv[j]
        piv = [r for r in M if r[col] != 0][0]
        if piv[col] < 0: piv = [-a for a in piv]
        M = [r for r in M if r[col] == 0 and any(r)]
        out.append(piv); col += 1
    return out
B = hnf(gens)
print("lattice rank", len(B), "index in Z^9 =", __import__("math").prod(b[next(i for i, a in enumerate(b) if a)] for b in B))
def member(v, B):
    v = v[:]
    for b in B:
        c = next(i for i, a in enumerate(b) if a)
        if v[c] % b[c]: return False
        q = v[c] // b[c]
        v = [a - q*bb for a, bb in zip(v, b)]
    return not any(v)
print("D in span(cosets of all order-3 subgroups, G)?", member(D, B))
# which functions with chi(f) = 0 mod 3 for all chi != chi0 are NOT in the span: the defining set {f: 3 | chi(f)}
