# Is "s < 2^((t-1)/4)" (global2.md V6) implied by case B's exact bound s^3 (4s - 1) < 2^(t+1)?  Search s = 0 mod 16
# with odd part > 1 and s^4 >= 2^(t-1) that still meet the case-B bound. Also the t <= 74 bound (Lemma S(b) branch).
import math
P = lambda x: (x**4 + 3*x*x + 4)//4
found = []
for t in range(10, 400):
    s = math.isqrt(math.isqrt(2**(t-1)))
    while s**4 < 2**(t-1): s += 1
    s = (s + 15)//16*16
    while s**3*(4*s - 1) < 2**(t+1):
        so = s
        while so % 2 == 0: so //= 2
        if so > 1: found.append((t, s)); break
        s += 16
print("case-B bound met with s >= 2^((t-1)/4), odd part > 1 (t < 400):", found[:8], len(found))
# Lemma S(b) small branch: largest s = 0 mod 16 with P(s)(4^t + 1 - s^2) <= P(2^t), t = 57..76, exact
for t in range(57, 77):
    R = 2**t; ok = lambda s: P(s)*(R*R + 1 - s*s) <= P(R)
    lo, hi = 1, math.isqrt(2*R)//16 + 2          # ok(16 lo) true; ok(16 hi) false (unimodal: initial segment)
    assert ok(16*lo) and not ok(16*hi)
    while hi - lo > 1:
        mid = (lo + hi)//2
        if ok(16*mid): lo = mid
        else: hi = mid
    s = 16*lo
    assert not P(s+16)*(R*R + 1 - (s+16)**2) <= P(R)
    print(t, s, "<= 2^37-16" if s <= 2**37 - 16 else "> 2^37-16")
