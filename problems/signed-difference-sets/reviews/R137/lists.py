"""R137 engine 0: the list of admissible line contractions for N36257, from scratch.

A line contraction b : Z11 -> Z of an SDS (363, 333, 54) along a map onto Z11 has fibres of C = 33, so
|b(h)| <= 33, sum b^2 = k + lam (C - 1), sum_h b(h) b(h+g) = lam C (g != 0), sum b = s = 141 (after
negation), sum |b| <= k with k - sum |b| even. With t = 3 a multiplier, b is constant on {0}, the squares
and the non-squares mod 11 (<3> = squares). Enumerate every (a, x, y) with |.| <= 33 and test the vector.
The first moment sum h b(h) mod 11 vanishes for every such vector (both orbits sum to 0 mod 11).
"""
p, k, lam, C, s = 11, 333, 54, 33, 141
QR = sorted({(i * i) % p for i in range(1, p)})
orbit3 = sorted({pow(3, e, p) for e in range(10)})
assert orbit3 == QR, (orbit3, QR)
print("squares mod 11:", QR, "= <3>")

def vec(a, x, y):
    return [a if h == 0 else (x if h in QR else y) for h in range(p)]

def demands(b, with_abs=True):
    if sum(b) != s: return False
    if sum(v * v for v in b) != k + lam * (C - 1): return False
    for g in range(1, p):
        if sum(b[h] * b[(h + g) % p] for h in range(p)) != lam * C: return False
    if with_abs:
        a = sum(abs(v) for v in b)
        if a > k or (k - a) % 2: return False
    return True

full, core = [], []
for a in range(-C, C + 1):
    for x in range(-C, C + 1):
        for y in range(-C, C + 1):
            b = vec(a, x, y)
            if demands(b, False):
                core.append(b)
                if demands(b, True): full.append(b)
print("vectors meeting sum, square sum, autocorrelation, bound:", len(core))
print("... and also the abs-sum and parity demands:", len(full))
for b in full: print(b, "moment mod 11 =", sum(h * b[h] for h in range(p)) % p)

lean_w = [
    [6, 9, 18, 9, 9, 9, 18, 18, 18, 9, 18],
    [6, 18, 9, 18, 18, 18, 9, 9, 9, 18, 9],
    [11, 8, 18, 8, 8, 8, 18, 18, 18, 8, 18],
    [11, 18, 8, 18, 18, 18, 8, 8, 8, 18, 8],
    [26, 9, 14, 9, 9, 9, 14, 14, 14, 9, 14],
    [26, 14, 9, 14, 14, 14, 9, 9, 9, 14, 9]]
print("Lean list w (N36257.lean lines 47-54) equals mine as a set:",
      sorted(map(tuple, lean_w)) == sorted(map(tuple, full)),
      "| equals the list without abs/parity:", sorted(map(tuple, lean_w)) == sorted(map(tuple, core)))
