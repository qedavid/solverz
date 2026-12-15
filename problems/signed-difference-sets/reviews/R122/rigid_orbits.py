"""Independent check of Lemma 2 on larger cyclic groups. By C9 (McFarland, gcd(v,m) = 1; Lean-proved integer form)
applied to X itself (n = m^2, mu = 0), a translate of any X with X X^(-1) = m^2 is fixed by H = units mod v that are
powers of every prime of m. So enumerate ALL H-invariant X with sum X = m, sum X^2 = m^2, and test the full
autocorrelation. Any nontrivial X on a group where gcd(v, M(m)) = 1 refutes Lemma 2."""
import math, sys
import numpy as np
from brute import m_ok, pf

def H_units(m, v):
    ps = list(pf(m))
    return [t for t in range(1, v) if math.gcd(t, v) == 1 and
            all(any(pow(p, f, v) == t for f in range(v)) for p in ps)] if v > 1 else [0]

def orbits(v, H):
    seen, out = set(), []
    for x in range(v):
        if x in seen: continue
        o = sorted({t * x % v for t in H}); seen |= set(o); out.append(o)
    return out

def nontrivial(v, m):
    H = H_units(m, v); orb = orbits(v, H); m2 = m * m
    L = [len(o) for o in orb]; r = len(orb)
    found, cnt = [], 0
    c = [0] * r
    # suffix capacity not needed: values bounded by l c^2 <= m^2
    def dfs(i, s, q):
        nonlocal cnt
        if q == m2:
            if s == m:
                cnt += 1
                X = np.zeros(v, dtype=np.int64)
                for o, ci in zip(orb, c):
                    if ci: X[o] = ci
                ac = np.array([int((X * np.roll(X, g)).sum()) for g in range(v)])
                if ac[0] == m2 and not ac[1:].any() and not (np.count_nonzero(X) == 1):
                    found.append(X.nonzero()[0].tolist()[:12])
            return
        if i == r: return
        rem = m2 - q
        if abs(m - s) > rem: return
        cmax = math.isqrt(rem // L[i])
        for ci in range(-cmax, cmax + 1):
            c[i] = ci
            dfs(i + 1, s + L[i] * ci, q + L[i] * ci * ci)
        c[i] = 0
    dfs(0, 0, 0)
    return cnt, found

if __name__ == "__main__":
    vmax = int(sys.argv[1]); mmax = int(sys.argv[2])
    checked = viol = 0
    for m in range(2, mmax + 1):
        for v in range(2, vmax + 1):
            vq = set(pf(v))
            if math.gcd(v, m) != 1: continue
            M = m_ok(m, vq)
            cnt, found = nontrivial(v, m)
            if M:
                checked += 1
                if found: viol += 1; print("VIOLATION", v, m, found[:2], flush=True)
            if v in (127, 5, 25, 55, 125, 155, 205, 635) and m == 4:
                print(f"  m=4 v={v}: M-cond {M}; knapsack-feasible H-invariant X {cnt}; nontrivial {len(found)}", flush=True)
        print(f"m={m}: groups Z_v, v<={vmax}, with gcd(v,M(m))=1: {checked} cumulative; violations {viol}", flush=True)
