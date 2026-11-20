"""Check 4: the 6 rows of H101, exactly, with own code. For every self-conjugate e (not only maximal ones):
allowed contraction values W in [-c, c] with h W = sigma mod m, and exact feasibility of
sum n_W = h, sum W n_W = sigma, sum W^2 n_W = n + lam c, for sigma = +s and -s; also without the congruence."""
import math, sys
from rlib import *
IDS = ['N10153', 'N25247', 'N25248', 'N33149', 'N33150', 'N39732']
R = {r['id']: r for r in rows()}
for i in IDS:
    r = R[i]; v, k, lam, dims = parse(r['key'])
    assert math.prod(dims) == v
    n = k - lam; m = math.isqrt(n); s2 = k + lam * (v - 1); s = math.isqrt(s2)
    assert m * m == n and s * s == s2
    print(f"{i} {r['key']} status={r['status']} n={n} m={m} s={s} primes(m)={primes(m)} exp={lcm_all(dims)}")
    E = sc_divisors(dims, m)
    print("  self-conjugate e:", E)
    for e in E:
        h = quot_size(dims, e); c = v // h
        if h < 2: continue
        out = []
        for sig in (s, -s):
            A = [w for w in range(-c, c + 1) if (h * w - sig) % m == 0]
            ok, wit = counts_feasible(A, h, sig, n + lam * c, want_witness=True)
            out.append(f"sigma={sig:+d} allowed W={A} feasible={ok}{' ' + str(wit) if ok else ''}")
        A0 = list(range(-c, c + 1))
        ok0 = counts_feasible(A0, h, s, n + lam * c)[0] if h * c <= 2000 else 'skip'
        print(f"  e={e} h={h} c={c}: " + ' | '.join(out) + f" | no congruence: feasible={ok0}")
