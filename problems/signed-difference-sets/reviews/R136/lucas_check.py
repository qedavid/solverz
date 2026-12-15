# Independent recomputation of global2.md s.2 (T+(f), T-(f)), via the Lucas V-sequence instead of U:
# V_n = omega^n + conj(omega)^n, V_0 = 2, V_1 = 1, V_{n+1} = V_n - 2 V_{n-1}. For p | 2^f - 1 (so conj omega^f = omega^-f
# mod p): omega^f = eps mod both primes over p  <=>  p | V_f - 2 eps. T+ : eps = -1 (p | V_f + 2); T- : eps = +1.
# Primitive part: primes with ord_p(2) = f exactly. Filter (Lemma W / s.7): every prime r | f has odd order mod p.
import sys, math
sys.path.insert(0, '.')
import lowprio
from r136nt import factor, is_prime
FMAX = int(sys.argv[1]); FMIN = int(sys.argv[2]) if len(sys.argv) > 2 else 3
def prim_primes(g, f, fq):
    for q in fq:
        while True:
            d = math.gcd(g, (1 << (f // q)) - 1)
            if d == 1: break
            g //= d
    return sorted(factor(g)) if g > 1 else []
def odd_order(r, p):
    m = p - 1
    while m % 2 == 0: m //= 2
    return pow(r, m, p) == 1
Vp, V = 2, 1            # V_0, V_1
n = 1; unf = 0; filt = 0; both_unf = []; two_unf = []; both_f = []; first2 = None; nprimes_unf = 0
while n < FMAX:
    Vp, V = V, V - 2 * Vp; n += 1
    if n % 2 == 0 or n < FMIN: continue
    f = n; M = (1 << f) - 1; fq = list(factor(f))
    Tp = prim_primes(math.gcd(M, V + 2), f, fq); Tm = prim_primes(math.gcd(M, V - 2), f, fq)
    if Tp or Tm:
        unf += 1; nprimes_unf += len(Tp) + len(Tm)
        if len(set(Tp) | set(Tm)) >= 2:
            two_unf.append(f)
            if first2 is None: first2 = f
        if Tp and Tm: both_unf.append(f)
    Fp = [p for p in Tp if all(odd_order(r, p) for r in fq)]
    Fm = [p for p in Tm if all(odd_order(r, p) for r in fq)]
    if Fp or Fm:
        filt += 1
        if Fp and Fm: both_f.append(f)
print(f"odd f <= {FMAX}: unfiltered: {unf} f with T+ or T- non-empty ({nprimes_unf} primes); first f with >= 2 primes: {first2};"
      f" {len(two_unf)} f with >= 2 primes; {len(both_unf)} with both T+ and T-")
print(f"filtered: {filt} f keep a T-set; f with both: {both_f}")
