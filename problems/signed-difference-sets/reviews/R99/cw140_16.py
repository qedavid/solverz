"""Positive control for chan4.py: a CW(140,16) (CW(4,4) x CW(7,4) on Z_28, inflated to 5Z_140),
its i-channel X in Z[i][Z_35], and the multiplier relation X(2y+b) = u X(y) for t = 37."""
import itertools
A4 = {0: -1, 1: 1, 2: 1, 3: 1}
A7 = {0: -1, 1: 1, 2: 1, 4: 1}
v = 140
D = [0] * v
for (a, ea), (b, eb) in itertools.product(A4.items(), A7.items()):
    x28 = next(z for z in range(28) if z % 4 == a and z % 7 == b)
    D[5 * x28 % v] = ea * eb
def corr(D, g): return sum(D[x] * D[(x + g) % len(D)] for x in range(len(D)))
print("weight", sum(abs(d) for d in D), "autocorr set", {corr(D, g) for g in range(1, v)})
# CRT x <-> (x mod 4, x mod 35); X(y) = sum_a D(a,y) i^a
X = [0j] * 35
for x in range(v):
    X[x % 35] += D[x] * (1j) ** (x % 4)
print("sum|X|^2", sum(abs(z) ** 2 for z in X),
      "max corr", max(abs(sum(X[(y + h) % 35] * X[y].conjugate() for y in range(35))) for h in range(1, 35)))
ok = [(b, u) for b in range(35) for u in [1, -1, 1j, -1j] if all(abs(X[(2 * y + b) % 35] - u * X[y]) < 1e-9 for y in range(35))]
print("multiplier 37 relations (b, u):", ok)
