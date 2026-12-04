"""Own implementation of Lemma S and Lemma S' (global.md s.2, s.4) on every (t, m, abelian H), t = T0..T1, and the
three kills of item 4. Differences from subds.py by design: order n' = 0 of the sub-difference set is allowed
(kappa = 2|K|, |K| = m: D contains Z_2 x K); kappa <= 2|K| is checked.
Usage: lemma_s_own.py T0 T1 > out"""
import sys, math
from ntlib import below_normal, factor, order_mod, group_types, exponent, kernel_size, is_prime
below_normal()

def isqrt_exact(x):
    if x < 0: return None
    r = math.isqrt(x); return r if r * r == x else None

def divisors_from(fac):
    ds = [1]
    for p, a in fac.items(): ds = [d * p ** i for d in ds for i in range(a + 1)]
    return sorted(ds)

def lemma_s(t, m, g):
    n = 4 ** t; k = n + 2 * m; w = 1
    for c in g: w *= c
    e = exponent(g); F = order_mod(2, e); fF = factor(F)
    for j in divisors_from(fF):
        r = F // j
        if r == 1 or min(factor(r)) <= 2 * m: continue
        K = kernel_size(g, math.gcd(pow(2, j, e) - 1, e))
        disc = 1 + 8 * m * (2 * K - 1); sq = isqrt_exact(disc)
        if sq is None: return F, f"S j={j} r={r} |K|={K}: kappa(kappa-1)={2*m*(2*K-1)} no root"
        kap = (1 + sq) // 2
        if kap > 2 * K: return F, f"S j={j} r={r} |K|={K}: kappa={kap} > 2|K|"
        if isqrt_exact(kap - 2 * m) is None: return F, f"S j={j} r={r} |K|={K}: order {kap-2*m} not a square"
        if K * (k - kap + 1) > w: return F, f"S j={j} r={r} |K|={K}: coset bound"
    for q in fF:
        if q == 2: continue
        if kernel_size(g, math.gcd(pow(2, F // q, e) - 1, e)) == 1 and (2 * m) % q not in (0, 2 % q):
            return F, f"S' q={q}: 2m mod q = {(2*m) % q}"
    return F, None

def params(t):
    n = 4 ** t
    for m in divisors_from(factor(n - 1)):
        w = n * (n - 1) // (4 * m) + n + m
        yield m, w

if __name__ == "__main__":
    T0, T1 = int(sys.argv[1]), int(sys.argv[2])
    for t in range(T0, T1 + 1):
        for m, w in params(t):
            for g in group_types(w):
                F, why = lemma_s(t, m, g)
                print(f"t={t} m={m} v={2*w} H={'x'.join(map(str, sorted(g)))} F={F}: {why or 'pass'}", flush=True)
