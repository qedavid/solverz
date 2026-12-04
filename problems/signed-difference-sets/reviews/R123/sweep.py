"""Sweep primes p = 1 mod 8: hits from actual cyclotomic numbers (all 3^9-1 patterns) vs the theorem's prediction.
Also: the target's fitted forms (forms.npy) evaluated at each p against the actual cyclotomic numbers.
usage: python sweep.py <mode> ; mode = small (all p <= 2e5) | sample (random + special forms up to 1e7)"""
import sys, random, math, time
import numpy as np
from octic import *

forms = np.load("../signed-lehmer/forms.npy")

def form_check(p, cyc, cls):
    def S(a, b):
        v = np.zeros(4, dtype=np.int64)
        for i in range(8):
            for j in range(8):
                e = (a * i + b * j) % 8
                v[e % 4] += cyc[i, j] * (1 if e < 4 else -1)
        return v
    s2, t = S(2, 2), S(1, 3)
    X, Y, A, B = int(s2[0]), int(s2[2]) // 2, int(t[0]), int(t[1])
    ok_rep = s2[1] == 0 and s2[3] == 0 and t[2] == 0 and t[1] == t[3] and X*X + 4*Y*Y == p and A*A + 2*B*B == p
    f = (p - 1) // 8
    i2 = int(cls[2])
    case = 2 * (f % 2) + (1 if i2 % 4 == 2 else 0)
    pred = forms[case] @ np.array([p, X, Y, A, B, 1], dtype=np.int64)
    return ok_rep and np.array_equal(pred, 64 * cyc), (X, Y, A, B, case, i2)

def primes_upto(n):
    sv = np.ones(n + 1, dtype=bool); sv[:2] = False
    for d in range(2, math.isqrt(n) + 1):
        if sv[d]: sv[d*d::d] = False
    return np.nonzero(sv)[0]

def run(ps, tag):
    bad, nform, allhits = [], 0, {}
    t0 = time.time()
    for p in ps:
        p = int(p)
        h, cyc, cls, g = hits(p)
        ok, info = form_check(p, cyc, cls)
        nform += ok
        if not ok: print("FORM MISMATCH", p, info, flush=True)
        exp = predicted(p)
        if set(h) != exp:
            bad.append(p); print("MISMATCH", p, "found", h, "expected", exp, flush=True)
        if h: allhits[p] = h
    print(tag, "primes", len(ps), "forms exact", nform, "mismatches", bad, "time %.0fs" % (time.time() - t0))
    for p, h in sorted(allhits.items()): print("  hit", p, h)

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "small":
        P = [p for p in primes_upto(200000) if p % 8 == 1]
        run(P, "all p<=2e5")
    else:
        lo, hi = int(float(sys.argv[2])), int(float(sys.argv[3])); n = int(sys.argv[4])
        rng = random.Random(int(sys.argv[5]) if len(sys.argv) > 5 else 7)
        spec = set()
        for c in (9, 25, 441, 1225, 49, 81, 121, 169, 225, 289):
            w = 0
            while c + 64 * w * w <= hi:
                q = c + 64 * w * w
                if q >= lo and is_prime(q): spec.add(q)
                w += 1
        for (a2, a1, a0) in ((18, 8, 1), (18, -8, 1), (18, -56, 49), (18, 56, 49), (8, 0, 1), (8, 0, 49)):
            b = -10**4
            while b <= 10**4:
                q = a2 * b * b + a1 * b + a0
                if lo <= q <= hi and q % 8 == 1 and is_prime(q): spec.add(q)
                b += 1
        rnd = set()
        while len(rnd) < n:
            q = rng.randrange(lo, hi) | 1
            q -= (q - 1) % 8
            if q >= lo and is_prime(q): rnd.add(q)
        print("special-form primes", len(spec), "random", len(rnd), flush=True)
        run(sorted(spec | rnd), f"sample [{lo},{hi}]")
