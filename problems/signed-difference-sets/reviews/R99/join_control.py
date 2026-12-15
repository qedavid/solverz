"""Positive control for join2.py's shift convention: explicit SDS D on Z_{2m}; its contraction c and
order-2 channel X on Z_m (u = m, eps = x mod 2), translated to their 2-fixed forms; the true pair with
gamma = b0 - b1 must pass every column and the count."""
import sys
def run(D):
    v = len(D); m = v // 2; k = sum(abs(d) for d in D)
    c = [D[h] + D[h + m] for h in range(m)]            # CRT not needed: fibre of h is {h, h+m}
    X = [(-1) ** (h % 2) * D[h] + (-1) ** ((h + m) % 2) * D[h + m] for h in range(m)]
    def fixed(f):
        return [b for b in range(m) if all(f[(2 * h + b) % m] == f[(h + b) % m] for h in range(m))]
    B0, B1 = fixed(c), fixed(X)
    def colok(a, b): return (a + b) % 2 == 0 and abs(a + b) <= 2 and abs(a - b) <= 2
    for b0 in B0:
        for b1 in B1:
            cf = [c[(y + b0) % m] for y in range(m)]; xf = [X[(y + b1) % m] for y in range(m)]
            g = (b0 - b1) % m
            ok = all(colok(cf[y], xf[(y + g) % m]) for y in range(m)) and \
                 sum(max(abs(cf[y]), abs(xf[(y + g) % m])) for y in range(m)) == k
            print("v", v, "b0", b0, "b1", b1, "gamma", g, "pair passes", ok)
# CW(14,4): -1 + x + x^2 + x^4 on Z_7 inflated by x -> x^2 into Z_14
D = [0] * 14
for e, s in [(0, -1), (1, 1), (2, 1), (4, 1)]: D[2 * e % 14] = s
run(D)
# SDS(14,14,10): G - 2*e
run([-1] + [1] * 13)
