# Step 2: decide a cyclic row Z_v = Z_u x Z_w (gcd(n, w) = 1) without T1399.
# C10 (Lean): some translate of D has coset sums on Z_w fixed by M = {t : t in <q> mod w for every prime q | n}.
# 1. enumerate every M-orbit-constant integer vector c on Z_w with |c| <= u and c*c^(-1) = n*delta + u*lam*J;
# 2. enumerate every {0,+-1} lift with those fibre sums and support exactly k (DFS, no hand reduction);
# 3. exact autocorrelation test of each lift.
# Usage: lift_search.py v k lam w
import sys, itertools, time, math
import numpy as np

def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def generated(q, m):
    s, x = set(), 1 % m
    while x not in s:
        s.add(x); x = x * q % m
    return s

def main():
    v, k, lam, w = map(int, sys.argv[1:5])
    u = v // w
    n = k - lam
    assert v == u * w and math.gcd(u, w) == 1 and math.gcd(n, w) == 1
    t0 = time.time()
    M = set(t for t in range(1, w) if math.gcd(t, w) == 1)
    for q in prime_factors(n):
        M &= generated(q, w)
    orbits, seen = [], set()
    for x in range(w):
        if x in seen: continue
        o = sorted({x * t % w for t in M}); seen.update(o); orbits.append(o)
    print(f"row ({v},{k},{lam}) on Z_{v}; n={n}; quotient Z_{w}, fibre size {u}; |M|={len(M)}; orbits {[len(o) for o in orbits]}")
    # 1. contraction vectors
    contractions = []
    for vals in itertools.product(range(-u, u + 1), repeat=len(orbits)):
        c = np.zeros(w, dtype=np.int64)
        for o, a in zip(orbits, vals): c[o] = a
        if int(np.abs(c).sum()) > k or (int(np.abs(c).sum()) - k) % 2: continue
        ok = int((c * c).sum()) == n + u * lam
        d = 1
        while ok and d < w:
            ok = int((c * np.roll(c, -d)).sum()) == u * lam; d += 1
        if ok: contractions.append(c)
    print(f"orbit-constant contraction vectors tested: {(2*u+1)**len(orbits)}; valid: {len(contractions)}")
    for c in contractions: print("  ", c.tolist())
    # 2. lifts. fibre over r = {r + w*j}; fillings by sum
    fill = {}
    for f in itertools.product((-1, 0, 1), repeat=u):
        fill.setdefault(sum(f), []).append(f)
    total_cand, found = 0, []
    for c in contractions:
        need = [abs(int(x)) for x in c]
        suffix = [0] * (w + 1)
        for r in range(w - 1, -1, -1): suffix[r] = suffix[r + 1] + need[r]
        batch, cur = [], np.zeros(v, dtype=np.int8)
        cand = 0
        def flush():
            nonlocal batch
            if not batch: return
            A = np.array(batch, dtype=np.int16)
            alive = np.ones(len(A), dtype=bool)
            for d in range(1, v // 2 + 1):
                idx = np.nonzero(alive)[0]
                if len(idx) == 0: break
                B = A[idx]
                alive[idx] = (B * np.roll(B, -d, axis=1)).sum(axis=1) == lam
            for i in np.nonzero(alive)[0]: found.append(A[i].tolist())
            batch = []
        def rec(r, supp):
            nonlocal cand
            if supp + suffix[r] > k: return
            if r == w:
                if supp == k:
                    cand += 1; batch.append(cur.copy())
                    if len(batch) >= 200000: flush()
                return
            for f in fill.get(int(c[r]), []):
                for j in range(u): cur[(r + w * j) % v] = f[j]
                rec(r + 1, supp + sum(1 for a in f if a))
            for j in range(u): cur[(r + w * j) % v] = 0
        rec(0, 0); flush()
        print(f"  contraction {c.tolist()[:6]}...: lifts with support {k}: {cand}")
        total_cand += cand
    print(f"candidates checked: {total_cand}; SDS found: {len(found)}; seconds {time.time()-t0:.1f}")
    for D in found[:5]:
        print("  SDS:", [(i, x) for i, x in enumerate(D) if x])

main()
