"""N38249 (375,26,1) on [5,5,15]: rule B blocking + Parseval, checked by brute force on PG(2,5)."""
import itertools
q = 5
vecs = [x for x in itertools.product(range(q), repeat=3) if any(x)]
def norm(x):
    i = next(j for j in range(3) if x[j]); inv = pow(x[i], -1, q)
    return tuple(a * inv % q for a in x)
pts = sorted(set(norm(x) for x in vecs)); idx = {p: i for i, p in enumerate(pts)}
lines = sorted(set(frozenset(idx[p] for p in pts if sum(a * b for a, b in zip(p, h)) % q == 0) for h in pts), key=sorted)
assert len(pts) == 31 and len(lines) == 31 and all(len(L) == 6 for L in lines)
lm = [sum(1 << i for i in L) for L in lines]
def blocks(S): return all(S & L for L in lm)
small = sum(1 for n in range(1, 6) for c in itertools.combinations(range(31), n) if blocks(sum(1 << i for i in c)))
six = [c for c in itertools.combinations(range(31), 6) if blocks(sum(1 << i for i in c))]
print('blocking sets of size <= 5:', small, '; of size 6:', len(six), 'all lines:', all(sum(1 << i for i in c) in lm for c in six))
# Parseval: 125 k_c = t_c^2 + 25 * 4 N_c (all nontrivial chars of Z5^3 have order 5; a point = 4 chars on one fibre)
t = [10, 5, 5]; sols = []
for N in itertools.product(range(32), repeat=3):
    if sum(N) != 31: continue
    ks = []
    for tc, Nc in zip(t, N):
        num = tc * tc + 100 * Nc
        if num % 125: break
        kc = num // 125
        if kc < abs(tc) or (kc - tc) % 2 or kc > 125: break
        ks.append(kc)
    else:
        if sum(ks) == 26 and min(N) >= 6: sols.append((N, ks))
print('count solutions (N_special, N_plain, N_plain), k_c:', sols)
print('every solution has a 6-point fibre:', all(6 in N for N, _ in sols))
