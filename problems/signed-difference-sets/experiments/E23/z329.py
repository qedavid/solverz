# Third route for (4606,3070,2046) = complement of LMS (ii), t = 5, on Gamma = Z_7 x Z_47 (kernel of order 7):
# plain enumeration without Cauchy-Schwarz pruning (only "partial sum of squares <= total"), a floating-point
# character test as filter, then exact brute-force autocorrelation of whatever passes.
# Listed Open in the La Jolla data for the group [7,658] = Z_2 x Z_7 x Z_7 x Z_47.
import itertools, math
import numpy as np
from rlib import *

P = [x for x in family(5) if x["m"] == 1023][0]
assert (P["v"], P["k"], P["lam"]) == (4606, 3070, 2046) and P["w"] == 47 * 49
n, R, k, lam, w = P["n"], P["R"], P["k"], P["lam"], P["w"]
G = Gamma([7, 47]); ker = w // G.N; N = G.N
sizes = G.sizes
big = [i for i, s in enumerate(sizes) if s == 69]
mid = [i for i, s in enumerate(sizes) if s == 23]
sml = [i for i, s in enumerate(sizes) if s == 3]
assert len(big) == 4 and len(mid) == 2 and len(sml) == 2 and sizes[0] == 1

def char_sq(vec):
    f = G.spread(vec).reshape(7, 47)
    return np.abs(np.fft.fft2(f.astype(float))) ** 2

def run(name, total, mu, lo, hi, c):
    # f = z + c; sum s z = total - cN; sum s z^2 = (n + mu) - 2c*total + c^2 N
    T1 = total - c * N
    T2 = (n + mu) - 2 * c * total + c * c * N
    rng = range(lo - c, hi - c + 1)
    cand = 0; ok = []
    for vb in itertools.product(rng, repeat=4):
        qb = 69 * sum(x * x for x in vb)
        if qb > T2: continue
        lb = 69 * sum(vb)
        for vm in itertools.product(rng, repeat=2):
            qm = qb + 23 * sum(x * x for x in vm)
            if qm > T2: continue
            lm = lb + 23 * sum(vm)
            for vs in itertools.product(rng, repeat=2):
                q2 = qm + 3 * sum(x * x for x in vs); l2 = lm + 3 * sum(vs)
                z0 = T1 - l2
                if z0 < lo - c or z0 > hi - c or q2 + z0 * z0 != T2: continue
                cand += 1
                vec = [0] * 9
                vec[0] = z0 + c
                for i, x in zip(big, vb): vec[i] = x + c
                for i, x in zip(mid, vm): vec[i] = x + c
                for i, x in zip(sml, vs): vec[i] = x + c
                ch = char_sq(vec)
                ch[0, 0] = n
                if np.max(np.abs(ch - n)) < 1e-6:
                    ac = G.autocorr_brute(vec)
                    assert ac[0] == n + mu and np.all(ac[1:] == mu)
                    ok.append(tuple(vec))
    print(f"{name} on Z_7 x Z_47, entries in [{lo},{hi}]: candidates (linear + quadratic) = {cand}, solutions = {len(ok)}", flush=True)
    return ok

run("W", R, 0, -ker, ker, 0)
run("X", k, 2 * lam * ker, 0, 2 * ker, 9)
# W without the kernel bound (|W| <= 32 is forced by WW*(0) = 1024): how the bound enters
Wfree, nc = all_invariant(G, n, 0, R, -R, R)
print(f"W on Z_7 x Z_47 without the kernel bound: {len(Wfree)} (candidates {nc}); max |entry|: {sorted(max(abs(x) for x in f) for f in Wfree)}")
Xfree, nc = all_invariant(G, n, 2 * lam * ker, k, -10**6, 10**6)
print(f"X on Z_7 x Z_47 without any bound: {len(Xfree)} (candidates {nc}); (min, max) entries: {sorted((min(f), max(f)) for f in Xfree)}")
