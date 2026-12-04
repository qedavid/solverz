"""xlists.abs2_vs and the support m = ceil(max|sigma r|) against mpmath at 80 digits (ties decided by r conj r)."""
import os, sys, random, math
import mpmath as mp
sys.path.insert(0, os.path.abspath("../../experiments/E34"))
import xlists as XL
J = XL.J
mp.mp.dps = 80
random.seed(7); bad = 0; tot = 0; ties = 0
for u in (6, 10, 12, 14, 15, 18, 20, 21, 24, 30):
    d = J.phi(u)
    for _ in range(300):
        r = [random.randint(-3, 3) for _ in range(d)]
        if not any(r): continue
        vals = [abs(sum(r[j] * mp.expj(2 * mp.pi * j * k / u) for j in range(d))) ** 2 for k in range(1, u) if math.gcd(k, u) == 1]
        mx = max(vals)
        for m2 in sorted({int(mp.floor(mx)), int(mp.ceil(mx)), int(mp.floor(mx)) - 1, 1, 4, 9, 16}):
            if m2 < 0: continue
            want = 0 if abs(mx - m2) < mp.mpf(10) ** -60 else (1 if mx > m2 else -1)
            ties += want == 0
            try: got = XL.abs2_vs(u, r, m2)
            except XL.NotExact: got = "NotExact"
            tot += 1
            if got != want: bad += 1; print("DIFFER", u, r, m2, got, want, mx)
print(f"{tot} comparisons, {ties} ties, {bad} differ")
