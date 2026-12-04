"""Brute force on a cyclic quotient Z_m (fibre c = v/m): integer F, |F| <= c, constant on the orbits of x -> t x,
sum = +-s, autocorrelation n[g=0] + lam c. Reports every solution count and how many are constant mod p.
Independent of A7 (no C4 demands, no node order)."""
import sys, math
from common_ref import rows

def orbits(m, t):
    seen = set(); out = []
    for x in range(m):
        if x not in seen:
            o = []; y = x
            while y not in o: o.append(y); y = y * t % m
            out.append(o); seen |= set(o)
    return out

def search(v, k, lam, m, t, p=None, cap=10**8):
    n = k - lam; c = v // m; s = math.isqrt(k + lam * (v - 1)); assert s * s == k + lam * (v - 1)
    O = orbits(m, t); O.sort(key=len, reverse=True); sz = [len(o) for o in O]
    sq = n + lam * c
    sols = []; cnt = 0
    suf = [0] * (len(O) + 1)
    for i in range(len(O) - 1, -1, -1): suf[i] = suf[i + 1] + sz[i]
    def rec(i, vals, S, Q):
        nonlocal cnt
        cnt += 1
        if cnt > cap: raise RuntimeError("cap")
        if i == len(O):
            if abs(S) != s or Q != sq: return
            F = [0] * m
            for o, a in zip(O, vals):
                for x in o: F[x] = a
            if all(sum(F[x] * F[(x + g) % m] for x in range(m)) == lam * c for g in range(1, m)):
                sols.append(F)
            return
        rem = suf[i]
        if i > 0:
            Nr = suf[i]; Qr = sq - Q
            if min((s - S) ** 2, (s + S) ** 2) > Qr * Nr: return
        for a in range(-c, c + 1):
            Q2 = Q + sz[i] * a * a
            if Q2 > sq: continue
            S2 = S + sz[i] * a; rest = suf[i + 1]
            if abs(S2) - rest * c > s: continue
            if S2 + rest * c < -s or (S2 - rest * c > s and S2 + rest * c < -s): continue
            if S2 + rest * c < s and S2 - rest * c > -s: continue
            vals.append(a); rec(i + 1, vals, S2, Q2); vals.pop()
    rec(0, [], 0, 0)
    const = [F for F in sols if p and len({a % p for a in F}) == 1]
    return dict(m=m, t=t, orbits=len(O), nodes=cnt, solutions=len(sols), const_mod_p=len(const) if p else None)

if __name__ == "__main__":
    R = rows()
    for spec in sys.argv[1:]:
        i, m, t, p = spec.split(":"); x = R[i]
        print(i, (x["v"], x["k"], x["lam"]), search(x["v"], x["k"], x["lam"], int(m), int(t), int(p)), flush=True)
