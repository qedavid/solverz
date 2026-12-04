"""Item 4 (b)-(d) in detail, and the arithmetic behind R1, R2 (global.md s.3) for t = 2..60."""
import math
from ntlib import below_normal, factor, order_mod, group_types, exponent, kernel_size, is_prime
below_normal()

def fam(t, m):
    n = 4 ** t; return n, n + 2 * m, n * (n - 1) // (4 * m) + n + m

print("== (b) (940050, 4114, 18), t = 6, m = 9")
n, k, w = fam(6, 9); print("v =", 2 * w, "k =", k, "w =", w, "=", factor(w))
for p in factor(w): print("  ord_%d(2) = %d" % (p, order_mod(2, p)), "ord_%d(2) = %d" % (p * p, order_mod(2, p * p)))
for g in group_types(w):
    e = exponent(g); F = order_mod(2, e); j = F // 29
    K = kernel_size(g, math.gcd(pow(2, j, e) - 1, e)); rhs = 18 * (2 * K - 1); r = math.isqrt(1 + 4 * rhs)
    print(f"  H={g} F={F} j=F/29={j} |K|={K} kappa(kappa-1)={rhs} disc 1+4*{rhs}={1+4*rhs} isqrt^2={r*r}")

print("== (c) (919886364978, 16777522, 306), t = 12, m = 153")
n, k, w = fam(12, 153); print("v =", 2 * w, "k =", k, "w =", w, "=", factor(w))
for p in sorted(factor(w)): print("  ord_%d(2) = %d = %s" % (p, order_mod(2, p), factor(order_mod(2, p))), "; ord mod p^2:", order_mod(2, p * p))
for g in group_types(w):
    e = exponent(g); F = order_mod(2, e)
    if F % 719: print("  H =", g, "F =", F, "not divisible by 719"); continue
    j = F // 719; K = kernel_size(g, math.gcd(pow(2, j, e) - 1, e)); rhs = 306 * (2 * K - 1); r = math.isqrt(1 + 4 * rhs)
    print(f"  H={g} F={F}={factor(F)} j={j} |K|={K} w/|K|={w//K} kappa(kappa-1)={rhs}: square disc? {r*r == 1+4*rhs}")

print("== (d) (279620266, 111848106, 44739242), t = 13, m = (4^13-1)/3")
m = (4 ** 13 - 1) // 3; n, k, w = fam(13, m); print("v =", 2 * w, "k =", k, "lambda =", 2 * m, "w =", w, "=", factor(w))
for p in factor(w): print("  %d prime: %s, ord_p(2) = %d = %s" % (p, is_prime(p), order_mod(2, p), factor(order_mod(2, p))))
F = order_mod(2, w); print("  F =", F, factor(F), "; 2^(F/3413) - 1 coprime to w:", math.gcd(pow(2, F // 3413, w) - 1, w) == 1,
                           "; 2m mod 3413 =", (2 * m) % 3413)

print("== R1 / R2 arithmetic, t = 2..60")
bad = []
for t in range(2, 61):
    n = 4 ** t; R = 2 ** t; w0 = 2 ** (2*t-1) + 2 ** (t-1) + 1; w1 = 2 ** (2*t-1) - 2 ** (t-1) + 1; w = w0 * w1
    ok = (4 * w == n * n + 3 * n + 4 and w0 - w1 == R and w0 == 2**(t-1)*(R+1) + 1 and w1 == 2**(t-1)*(R-1) + 1
          and w % 3 == 2 and w % 5 != 0)
    # (2): class in H0, q_c <= floor(w0 / 2^t); kappa >= n + 4 - 2 q_c, kappa(kappa-1) <= 2(2w/q_c - 1) with q_c >= 7
    qmax = w0 // R; kap = n + 4 - 2 * qmax
    ok2 = qmax <= 2 ** (t - 1) and kap * (kap - 1) * 7 > 2 * (2 * w - 7)
    # (3): class a proper part of H1: q_c <= w1/7
    kap3 = n + 4 - 2 * (w1 // 7); ok3 = kap3 * (kap3 - 1) * 7 > 2 * (2 * w - 7)
    # (4): class = H1: Lemma Q needs m- w1 + 2^t q <= w (feasible) -> no contradiction expected there
    if not (ok and ok2 and ok3): bad.append(t)
print("  identities, mod 3/5, steps (2) and (3) fail for t in", bad)

def Pf(s): return (s ** 4 + 3 * s * s + 4) // 4
print("  s = 0 mod 4 with both (s^2 +- s + 2)/2 = +-1 mod 8 <=> s = 0 mod 16, s < 10^5:",
      all(((((s*s+s+2)//2) % 8 in (1, 7)) and (((s*s-s+2)//2) % 8 in (1, 7))) == (s % 16 == 0) for s in range(4, 10**5, 4)))
print("  P(s) odd <=> s = 0 mod 4, s < 10^4:", all((Pf(s) % 2 == 1) == (s % 4 == 0) for s in range(0, 10**4)),
      " 4P(s) = s^4+3s^2+4 exact for even s:", all(4 * Pf(s) == s**4 + 3*s*s + 4 for s in range(0, 10**4, 2)))
print("  s_max(t): largest s with s^2 < n and P(s)(n+1-s^2) <= P(2^t); also check no s with s^2 in the upper branch")
worst = 0
for t in range(2, 61):
    n = 4 ** t; W = Pf(2 ** t)
    def okb(s): return Pf(s) * (n + 1 - s * s) <= W
    lo, hi = 0, 2 ** t - 1          # g(x) = P(s)(n+1-x) is unimodal in x = s^2 (g' = (-3x^2 + (2n-4)x + 3n - 1)/4)
    peak = math.isqrt(((2*n - 4) + math.isqrt((2*n-4)**2 + 12*(3*n-1))) // 6)
    a, b = 0, min(peak, 2 ** t - 1)
    while a < b:
        mid = (a + b + 1) // 2
        if okb(mid): a = mid
        else: b = mid - 1
    smax = a; upper = [s for s in (2 ** t - 1,) if okb(s)]
    s16 = smax - smax % 16
    if t >= 20 and t % 4 == 0 or t in (55, 56, 57): print(f"   t={t}: s_max={smax} (2^(t/2)={2**(t/2):.1f}), largest s=0 mod 16: {s16}; s=2^t-1 allowed: {bool(upper)}")
    if t <= 56: worst = max(worst, s16)
print("  max over t <= 56 of the largest admissible s = 0 mod 16:", worst, "<= 2.7e8:", worst <= 2.7e8)
