"""Independent self-conjugacy box test on quotients. For H = G/U (|U| = c), p not dividing |H|, p self-conjugate mod
exp(H), p^(2j) | n: the image coefficients a_x are all = t mod p^j, lie in [lo, c] (lo = 0 for a DS, -c for an SDS),
sum to S (S = k for a DS; +-s for an SDS) and their squares sum to Q = k + lam (c - 1). kill() returns a witness
(p, j, quotient) when no multiset of |H| such values exists for any t."""
import itertools, math, sys
sys.path.insert(0, "."); from turyn import divisors, selfconj; from fac import factorint
def feasible(vals, R, S, Q):
    vals = sorted(vals)
    if len(vals) > 3:  # exact integer program (HiGHS); a reported solution is re-checked in integers
        import numpy as np
        from scipy.optimize import milp, LinearConstraint, Bounds
        A = np.array([[1] * len(vals), vals, [x * x for x in vals]], dtype=float)
        r = milp(c=np.zeros(len(vals)), constraints=LinearConstraint(A, [R, S, Q], [R, S, Q]),
                 integrality=np.ones(len(vals)), bounds=Bounds(0, R))
        if r.status == 2: return False
        if r.status != 0: return True  # undecided: conservative
        n = [round(x) for x in r.x]
        assert sum(n) == R and sum(a * b for a, b in zip(n, vals)) == S and sum(a * b * b for a, b in zip(n, vals)) == Q
        return True
    def rec(i, R, S, Q):
        W = vals[i:]
        if R == 0: return S == 0 and Q == 0
        if not W: return False
        if not (R * W[0] <= S <= R * W[-1]): return False
        if Q * R < S * S or Q > R * max(w * w for w in W): return False
        if len(W) == 1: return S == R * W[0] and Q == R * W[0] ** 2
        if len(W) == 2:  # n0 + n1 = R, n0 w0 + n1 w1 = S
            w0, w1 = W
            if (S - R * w0) % (w1 - w0): return False
            n1 = (S - R * w0) // (w1 - w0); n0 = R - n1
            return n0 >= 0 and n1 >= 0 and n0 * w0 * w0 + n1 * w1 * w1 == Q
        w = W[0]
        for m in range(R + 1):
            if m * w * w > Q: break
            if rec(i + 1, R - m, S - m * w, Q - m * w * w): return True
        return False
    return rec(0, R, S, Q)
def kill(v, k, lam, ms, ds_mode):
    n = k - lam
    if ds_mode: Ss = [k]
    else:
        t = k + lam * (v - 1); s = math.isqrt(t)
        if s * s != t: return ("no s",)
        Ss = sorted({s, -s})
    for p, e in factorint(n).items():
        j = e // 2
        if j == 0: continue
        q = p ** j
        for ds in sorted(itertools.product(*[[d for d in divisors(m) if d % p] for m in ms]), key=math.prod, reverse=True):
            h = math.prod(ds)
            if h == 1 or not selfconj(p, math.lcm(*ds)): continue
            c = v // h; lo = 0 if ds_mode else -c; Q = k + lam * (c - 1)
            if all(not feasible([x for x in range(lo, c + 1) if (x - t) % q == 0], h, S, Q) for t in range(q) for S in Ss):
                return (p, j, ds)
    return None
