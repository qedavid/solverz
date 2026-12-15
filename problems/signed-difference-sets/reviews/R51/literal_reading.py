"""C46's text says 'C21's hypotheses: p^b | n'. Read literally (b = v_p(n) instead of floor(v_p(n)/2)) the
claim kills the Paley SDS (5,4,-1) in Z5 (N1, exists). With Lean's hypothesis p^e | n, 2b <= e, b = 0 there."""
import itertools
def maxMarked(c, y): return c if (c - y) % 2 == 0 else c - 1
def types_ok(wt, p, q, c, dmax):
    w0, w1, w2, w3, wA, wM = wt; worst = None
    for cls in range(q):
        vals = [y for y in range(-c, c + 1) if (y - cls) % q == 0]
        for t in itertools.combinations_with_replacement(vals, p):
            S, T = sum(t), sum(y * y for y in t)
            if p * T - S * S > dmax: continue
            row = w0 + w1 * S + w2 * S * S + sum(w3 * y * y + wA * abs(y) - wM * maxMarked(c, y) for y in t)
            worst = row if worst is None else min(worst, row)
    return worst
v, k, lam, p = 5, 4, -1, 5
n = k - lam; c = 1; r, K = 1, 1
s2 = k + lam * (v - 1); s = int(round(s2 ** 0.5)); assert s * s == s2
Q0 = k + lam * (c - 1); Q1 = k + lam * (p * c - 1); dmax = p * Q0 - Q1
# the Paley set: squares +1, non-squares -1
D = [0] + [1 if pow(x, 2, 5) in (1, 4) and x in (1, 4) else -1 for x in range(1, 5)]
assert all(sum(D[x] * D[(x + g) % 5] for x in range(5)) == lam for g in range(1, 5)) and sum(map(abs, D)) == k
print("Paley D", D, "coset values congruent mod 5?", len({d % 5 for d in D}) == 1)
wt = (0, 0, 1, -5, 0, 0)
for b, label in ((1, "literal p^b | n, b = 1"), (0, "Lean p^(2b) | n, b = 0")):
    total = wt[0] * r * K + wt[1] * s + wt[2] * Q1 + wt[3] * Q0 + (wt[4] - wt[5]) * k
    mn = types_ok(wt, p, p ** b, c, dmax)
    print(label, "min row", mn, "total", total, "KILLS" if mn >= 0 and total < 0 else "no kill")
