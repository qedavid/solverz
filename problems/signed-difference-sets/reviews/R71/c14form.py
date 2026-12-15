"""For the user: the 6 kills restated as C13/C14 with modulus q' = m / gcd(h, m) (p | |H| allowed) and the residue t0
pinned by h t0 = s' mod m (plus gcd(h, m) | s'). Exact integers; both signs s' = +-s."""
import math
from rlib import rows, parse, quot_size
R = {r['id']: r for r in rows()}
E = dict(N10153=34, N25247=34, N25248=34, N33149=10, N33150=50, N39732=38)
for i, e in E.items():
    v, k, lam, g = parse(R[i]['key']); n = k - lam; m = math.isqrt(n); s = math.isqrt(k + lam * (v - 1))
    h = quot_size(g, e); c = v // h; gg = math.gcd(h, m); q = m // gg; Q = n + lam * c
    for sp in (s, -s):
        if sp % gg: print(i, sp, 'gcd(h,m) does not divide s: kill'); continue
        t0 = [t for t in range(q) if (h * t - sp) % m == 0]
        for t in t0:
            S1n = sp - h * t; S2n = Q - 2 * t * sp + h * t * t
            if S1n % q or S2n % (q * q): print(i, sp, t, 'C13 integrality fails'); continue
            S1, S2 = S1n // q, S2n // (q * q)
            lo = -((c + t) // q); hi = (c - t) // q
            box = (lo + hi) * S1 - h * lo * hi
            print(f"{i} e={e} h={h} c={c} q'={q} s'={sp:+d} t0={t}: S1={S1} S2={S2} y in [{lo},{hi}] C14 needs S2 <= {box}: {'KILL' if S2 > box else 'pass'}")
