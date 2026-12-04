"""Check paper A, Prop 4.2: D = C0 - C2 + C3 + C4 (eighth-order cyclotomic classes of GF(25)) is a (25,12,1) SDS."""
def mul(a, b):  # (a0 + a1 x)(b0 + b1 x), x^2 = -2 = 3 mod 5
    return ((a[0] * b[0] + 3 * a[1] * b[1]) % 5, (a[0] * b[1] + a[1] * b[0]) % 5)
w, pw = (1, 1), [(1, 0)]
for _ in range(23):
    pw.append(mul(pw[-1], w))
assert len(set(pw)) == 24, "w not primitive"
C = [{pw[(i + 8 * j) % 24] for j in range(3)} for i in range(8)]
D = {}
for i, s in ((0, 1), (2, -1), (3, 1), (4, 1)):
    for g in C[i]:
        D[g] = s
els = [(a, b) for a in range(5) for b in range(5)]
cors = {sum(D.get(g, 0) * D.get(((g[0] + y[0]) % 5, (g[1] + y[1]) % 5), 0) for g in els) for y in els if y != (0, 0)}
print("k =", len(D), "P =", sum(1 for s in D.values() if s > 0), "autocorrelations at y != 0:", cors)
