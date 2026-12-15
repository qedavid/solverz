"""Independent rerun of B.3's last paragraph: (4606,3070,2046) difference set, contraction to Q = Z7 x Z47
(fibre 14), a translate fixed by y -> 2y. List integer vectors constant on the orbits of 2 with sum k and
sum of squares n + 14*lambda (no bound on entries; backtracking with the Cauchy-Schwarz cut R^2 <= T*P),
then test the autocorrelation via |chi(A)|^2 = n for every nontrivial character."""
import numpy as np, math, sys
sys.setrecursionlimit(100)
v, k, lam = 4606, 3070, 2046
n = k - lam; F = 14; S = k; Q = n + F * lam
seen = set(); orbits = []
for p in [(a, b) for a in range(7) for b in range(47)]:
    if p in seen: continue
    o = []; q = p
    while q not in o:
        o.append(q); q = (2 * q[0] % 7, 2 * q[1] % 47)
    seen |= set(o); orbits.append(o)
orbits.sort(key=len, reverse=True)
sizes = [len(o) for o in orbits]
print('orbits', len(orbits), sizes, 'sum', S, 'sumsq', Q)
suffix = [sum(sizes[i:]) for i in range(len(sizes) + 1)]
sols = []
def rec(i, R, P, xs):
    T = suffix[i]
    if T == 0:
        if R == 0 and P == 0: sols.append(tuple(xs))
        return
    if R * R > T * P or P < 0: return
    s = sizes[i]; b = math.isqrt(P // s)
    for x in range(-b, b + 1):
        R2, P2 = R - s * x, P - s * x * x
        if P2 < 0: continue
        if R2 * R2 > (T - s) * P2: continue
        xs.append(x); rec(i + 1, R2, P2, xs); xs.pop()
rec(0, S, Q, [])
print('integer solutions (no bound):', len(sols))
print('of them with 0 <= entries <= 14:', sum(all(0 <= x <= F for x in t) for t in sols))
hits = 0
for t in sols:
    A = np.zeros((7, 47))
    for o, x in zip(orbits, t):
        for (a, b2) in o: A[a, b2] = x
    P = np.abs(np.fft.fft2(A)) ** 2
    P[0, 0] = n
    if np.allclose(P, n, atol=1e-6): hits += 1
print('vectors with |chi(A)|^2 = n at every nontrivial chi:', hits)
