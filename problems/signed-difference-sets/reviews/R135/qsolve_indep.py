# Independent QSOLVE: all 2-invariant X-bar on Z_p x Z_q (gcd(ord_p 2, ord_q 2) = 1, g_p, g_q in {1, 2}, every
# g = 2 prime = 7 mod 8, so K_p, K_q are Q or Q(sqrt(-p)), Q(sqrt(-q))) from the character values, exactly.
# Own formulation: y = (y1, y2) by CRT, base character zeta_p^y1 zeta_q^y2, values x_d in K = Q(gp, gq),
# gp = Gauss sum of p (gp^2 = -p), gq likewise. Level pq values: every x in K with x conj(x) = 4^t, obtained from
# its relative norms N1 = x a(x) in Q(gp), N2 = x b(x) in Q(gq) (|N_i| = 4^t, complete lists) by
# x = (s + gq*beta)/2, s = x + a(x) = sqrt(T + a(T) + 2 N1), gq*beta = x - a(x), T = x^2 = N1 N2 / 4^t; each candidate
# is checked exactly (x^2 = T, x a(x) = N1, x b(x) = N2, x conj x = 4^t). Elements of norm 4^T in Q(sqrt(-D)) are
# +-2^T rho^k from the shortest vector of P^(2 c0) (Lagrange reduction; c0 by r135lib.least_c).
import sys, math
from fractions import Fraction as Fr
from r135lib import least_c, legendre, ord2p, lowprio

def gen_P2c(D, c):
    """generator (u, v) of P^(2c) ((u + v sqrt(-D))/2, norm 4^c), by Lagrange reduction of the ideal lattice."""
    from r135lib import sqrt_mod_2pow
    j = 2 * c
    b = sqrt_mod_2pow(D, j + 4) % (1 << (j + 1))
    N = lambda x: (x[0] * x[0] + D * x[1] * x[1])
    B = lambda x, y: (x[0] * y[0] + D * x[1] * y[1])
    e1, e2 = (1 << (j + 1), 0), (b, 1)
    while True:
        if N(e2) < N(e1): e1, e2 = e2, e1
        mu = round(Fr(B(e1, e2), N(e1)))
        if mu == 0: break
        e2 = (e2[0] - mu * e1[0], e2[1] - mu * e1[1])
    assert N(e1) == 4 * 4 ** c, (D, c)
    return e1

def norm_elems(D, T):
    """all (A, B) with A + B sqrt(-D) of norm 4^T (A, B in (1/2)Z), complete."""
    c0 = least_c(D, T)
    out = {(Fr(2 ** T), Fr(0)), (Fr(-2 ** T), Fr(0))}
    if c0 is None: return sorted(out)
    u, v = gen_P2c(D, c0)
    g = (Fr(u, 2), Fr(v, 2))
    mul = lambda x, y: (x[0] * y[0] - D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    for k in range(1, T // c0 + 1):
        x = (Fr(2 ** (T - k * c0)), Fr(0))
        for _ in range(k): x = mul(x, g)
        for s in (1, -1):
            out.add((s * x[0], s * x[1])); out.add((s * x[0], -s * x[1]))
    for (A_, B_) in out: assert A_ * A_ + D * B_ * B_ == 4 ** T
    return sorted(out)

class K4:
    """c0 + c1 gp + c2 gq + c3 gp gq, gp^2 = -p, gq^2 = -q."""
    def __init__(s, p, q): s.p, s.q = p, q
    def mul(s, x, y):
        P, Q = -s.p, -s.q
        a0, a1, a2, a3 = x; b0, b1, b2, b3 = y
        return (a0*b0 + P*a1*b1 + Q*a2*b2 + P*Q*a3*b3, a0*b1 + a1*b0 + Q*(a2*b3 + a3*b2),
                a0*b2 + a2*b0 + P*(a1*b3 + a3*b1), a0*b3 + a3*b0 + a1*b2 + a2*b1)
    def sig(s, x, e1, e2): return (x[0], e1 * x[1], e2 * x[2], e1 * e2 * x[3])

def qsqrt_imag(a, b, D):
    """all c + d sqrt(-D) with square a + b sqrt(-D) (Fractions)."""
    def rs(x):
        if x < 0: return None
        n, d = x.numerator, x.denominator; rn, rd = math.isqrt(n), math.isqrt(d)
        return Fr(rn, rd) if rn * rn == n and rd * rd == d else None
    n = rs(a * a + D * b * b)
    if n is None: return []
    c, d = rs((a + n) / 2), rs((n - a) / (2 * D))
    if c is None or d is None: return []
    return list({(sc * c, sd * d) for sc in (1, -1) for sd in (1, -1) if 2 * (sc * c) * (sd * d) == b
                 and (sc * c) ** 2 - D * (sd * d) ** 2 == a})

def pq_values(t, p, q):
    k4 = K4(p, q); R = 4 ** t
    V1 = norm_elems(p, 2 * t); V2 = norm_elems(q, 2 * t)
    out = set()
    for (A1, B1) in V1:
        N1 = (A1, B1, Fr(0), Fr(0))
        for (A2, B2) in V2:
            N2 = (A2, Fr(0), B2, Fr(0))
            T = tuple(c / R for c in k4.mul(N1, N2))
            aT = k4.sig(T, 1, -1)
            S = tuple(x + y + 2 * z for x, y, z in zip(T, aT, N1))      # in Q(gp)
            Dm = tuple(x + y - 2 * z for x, y, z in zip(T, aT, N1))     # = (gq beta)^2 = -q beta^2, in Q(gp)
            assert S[2] == S[3] == 0 and Dm[2] == Dm[3] == 0
            for (s0, s1) in qsqrt_imag(S[0], S[1], p):
                for (b0, b1) in qsqrt_imag(-Dm[0] / q, -Dm[1] / q, p):
                    x = (s0 / 2, s1 / 2, b0 / 2, b1 / 2)
                    if (k4.mul(x, x) == T and k4.mul(x, k4.sig(x, 1, -1)) == N1 and k4.mul(x, k4.sig(x, -1, 1)) == N2
                            and k4.mul(x, k4.sig(x, -1, -1)) == (Fr(R), 0, 0, 0)):
                        out.add(x)
    return sorted(out)

def qsolve(t, p, q, k, w):
    R = 2 ** t
    fp, fq = ord2p(p), ord2p(q)
    assert math.gcd(fp, fq) == 1
    gp, gq = (p - 1) // fp, (q - 1) // fq
    for P_, g_ in ((p, gp), (q, gq)): assert g_ == 1 or (g_ == 2 and P_ % 8 == 7)
    Vp = [(a, b, Fr(0), Fr(0)) for (a, b) in (norm_elems(p, t) if gp == 2 else [(Fr(R), 0), (Fr(-R), 0)])]
    Vq = [(a, Fr(0), b, Fr(0)) for (a, b) in (norm_elems(q, t) if gq == 2 else [(Fr(R), 0), (Fr(-R), 0)])]
    if gp == 2 and gq == 2: Vpq = pq_values(t, p, q)
    elif gp == 2: Vpq = Vp
    elif gq == 2: Vpq = Vq
    else: Vpq = [(Fr(R), 0, 0, 0), (Fr(-R), 0, 0, 0)]
    nqr = lambda P_: next(x for x in range(2, P_) if legendre(x, P_) == -1)
    cl_p, cl_q = [0, 1, nqr(p)], [0, 1, nqr(q)]
    S = lambda y, P_: P_ - 1 if y == 0 else -1
    G = lambda y, P_: 0 if y == 0 else P_ * legendre(y, P_)       # gp * sum_c (c/p) zeta^(-c y) = p (y/p), p = 3 mod 4
    orbits = [(y1, y2) for y1 in cl_p for y2 in cl_q]
    Lp = [[x[0] * S(y1, p) + x[1] * G(y1, p) for (y1, y2) in orbits] for x in Vp]
    Lq = [[x[0] * S(y2, q) + x[2] * G(y2, q) for (y1, y2) in orbits] for x in Vq]
    Lpq = [[x[0] * S(y1, p) * S(y2, q) + x[1] * G(y1, p) * S(y2, q) + x[2] * S(y1, p) * G(y2, q) + x[3] * G(y1, p) * G(y2, q)
            for (y1, y2) in orbits] for x in Vpq]
    top = 2 * w // (p * q)
    sols = []
    for i, lp in enumerate(Lp):
        for j, lq in enumerate(Lq):
            for m, lr in enumerate(Lpq):
                vals = []
                for o in range(9):
                    num = k + lp[o] + lq[o] + lr[o]
                    if num.denominator != 1 or num.numerator % (p * q): break
                    xv = num.numerator // (p * q)
                    if not 0 <= xv <= top: break
                    vals.append(xv)
                else:
                    sols.append(vals)
    return len(Vp), len(Vq), len(Vpq), sols

if __name__ == "__main__":
    lowprio()
    fam = lambda t: (2 ** t * 3 * 2 ** (t - 1), (3 * 2 ** (t - 1)) ** 2 - 1)
    cases = [("control m=1 member t=5", 5, 7, 23, 1026, 262913, 8), ("control t=14", 14, 5, 7) + fam(14) + (140,),
             ("control t=20", 20, 5, 71) + fam(20) + (6,), ("control t=23", 23, 11, 7) + fam(23) + (220,),
             ("kill t=5", 5, 47, 7) + fam(5) + (0,), ("kill t=64", 64, 311, 39679) + fam(64) + (0,),
             ("kill t=72", 72, 239, 12341551) + fam(72) + (0,), ("kill t=79", 79, 86783, 144585291773396887423) + fam(79) + (0,),
             ("kill t=95", 95, 59421121885698253195157962751, 7) + fam(95) + (0,)]
    for name, t, p, q, k, w, expect in cases:
        assert w % (p * q) == 0
        a, b, c, sols = qsolve(t, p, q, k, w)
        print(f"{name}: Z_{p} x Z_{q}: |V_p| = {a}, |V_q| = {b}, |V_pq| = {c}, X-bar solutions {len(sols)} "
              f"(FAM2/COMPUTE: {expect})", flush=True)
