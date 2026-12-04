# Numeric checks of the counting steps of global.md s.7 / global2.md s.6, the size lemma, and Lemma V6's bounds.
import sys
P = lambda x: (x**4 + 3*x*x + 4)//4
Pp = lambda x: (x*x + x + 2)//2
Pm = lambda x: (x*x - x + 2)//2
bad = []
for s in range(16, 20001, 4):          # s = 0 mod 4 (P(s) odd); the claims need s = 0 mod 16, test more
    N = P(s)
    assert N % 3 and N % 5 and N % 2
    def kills(q):                       # step (1): kappa' >= s^2+4-2q, kappa'(kappa'-1) <= 2(2N/q - 1)
        kp = s*s + 4 - 2*q
        return kp > 0 and kp*(kp - 1) > 2*(2*N/q - 1)
    # (2) K_T inside the P+ factor: q <= P+(s)/s; worst case LHS at q max, RHS at q = 7
    qmax = Pp(s) // s
    kp = s*s + 4 - 2*qmax
    if not kp*(kp-1) > 2*(2*N/7 - 1): bad.append(("(2)", s))
    # (3) K_T a proper part of the P- factor: 7 <= q <= P-(s)/7
    qmax = Pm(s) // 7
    kp = s*s + 4 - 2*qmax
    if not kp*(kp-1) > 2*(2*N/7 - 1): bad.append(("(3)", s))
    # size lemma: x even, 0 < x < s, P(x)(s^2+1-x^2) <= P(s) => P(x) < P-(s)
    for x in range(2, s, 2):
        if P(x)*(s*s + 1 - x*x) <= N and P(x) >= Pm(s): bad.append(("size", s, x))
print("s = 16..20000 step 4: violations", bad[:10], len(bad))
# V6 consequences: smallest t with an admissible s >= 2^37 + 16 (s = 0 mod 16, odd part > 1), exact integers
s0 = 2**37 + 16
for t in range(145, 152):
    A = 16*P(s0) <= 2**t - s0
    B = (4*s0 - 1)*P(s0) <= 2**(t-1)*s0 - 1
    print(t, "A" if A else "-", "B" if B else "-")
# s = 2^37 itself (excluded only because f | s needs an odd part > 1): case B at t = 149?
s1 = 2**37
print("s=2^37, t=149, case-B size inequality (4s-1)P(s) <= 2^148 s - 1:", (4*s1-1)*P(s1) <= 2**148*s1 - 1)
