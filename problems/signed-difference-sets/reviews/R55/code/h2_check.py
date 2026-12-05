"""O4: exhaustive check of H2's step inside G[2] without the pattern analysis.
(256,246,182), s=216, mu=6, Z = 10 zeros, N = 15 minus, H = G[2] = Z_2^4, 16 cosets.
Per involution h: unordered pairs P_Z(h) + 2 P_ZN(h) + 4 P_N(h) = mu/2 = 3, so P_N = 0: <= 1 minus per coset.
15 minus elements in 16 cosets -> 15 cosets with exactly one (put it at offset 0), one coset C0 with none.
Contribution of a minus coset with zero offsets S (0 not in S): pairs(S,h) + 2[h in S]; of C0 with offsets S: pairs(S,h).
Find all ways: one S0 for C0 plus a multiset of S_i (i=1..15, possibly empty) with total = 3 at all 15 h, sum |S| = 10."""
import itertools, numpy as np
H = range(16)
def contrib(S, minus):
    c = [0] * 16
    for x, y in itertools.combinations(S, 2): c[x ^ y] += 1
    if minus:
        for x in S: c[x] += 2
    return tuple(c[1:])
minus_types = {}
for r in range(0, 11):
    for S in itertools.combinations(range(1, 16), r):
        c = contrib(S, True)
        if max(c, default=0) <= 3: minus_types.setdefault(c, []).append(S)
c0_types = {}
for r in range(0, 11):
    for S in itertools.combinations(range(16), r):
        c = contrib(S, False)
        if max(c, default=0) <= 3: c0_types.setdefault((c, r), []).append(S)
assert all(len({len(S) for S in Ss}) == 1 for Ss in minus_types.values())
print("minus-coset contribution vectors <= 3:", len(minus_types), " C0 vectors:", len(c0_types))
mt = sorted(minus_types.items(), key=lambda kv: -sum(kv[0]))
mt_nonempty = [(np.array(c), len(Ss[0]), Ss) for c, Ss in mt if sum(c) > 0]
size_of = lambda Ss: {len(S) for S in Ss}
# sizes are determined by the vector? (sum c = C(z,2) + 2z for minus cosets)
sols = []
target = np.full(15, 3)
def dfs(i, rem, zleft, ncos, chosen):
    if not rem.any():
        if zleft == 0: sols.append(list(chosen))
        return
    if ncos == 0: return
    for j in range(i, len(mt_nonempty)):
        c, z, Ss = mt_nonempty[j]
        if z > zleft or (c > rem).any(): continue
        chosen.append(j); dfs(j, rem - c, zleft - z, ncos - 1, chosen); chosen.pop()
count_by_c0 = {}
for (c0, z0), S0s in c0_types.items():
    rem = target - np.array(c0)
    if (rem < 0).any(): continue
    before = len(sols)
    dfs(0, rem, 10 - z0, 15, [])
    for s in sols[before:]:
        count_by_c0.setdefault(z0, []).append((c0, s))
for z0, L in sorted(count_by_c0.items()):
    print("z in C0 =", z0, ": solutions (C0 vector, multiset of minus-coset types):", len(L),
          " minus-coset zero sizes:", sorted({tuple(sorted(mt_nonempty[j][1] for j in s)) for _, s in L}))
