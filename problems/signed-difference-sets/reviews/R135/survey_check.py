# Independent re-run of FAM2's survey tools (Lemma Q, MR with quadratic and biquadratic levels, MR2q) for t in
# [T0, T1]; own factoring (Pollard-Brent), Pratt-certified primes, own rigidity tests (r135lib). Lists what each
# closes and what is left; compare with scratch/lander/round2/fam2_survey-3-130.out.
import sys, math, itertools, time
from r135lib import *

def level_field(ps, fs):
    """level d = prod ps (squarefree): ('Q'), ('real'), ('imagquad', D), ('biquad', [D's of imaginary quadratic
    subfields]) or ('other', g). Quadratic characters trivial on <2> found by evaluating at 2 and -1."""
    d = math.prod(ps)
    fac = {p: 1 for p in ps}
    phi = math.prod(p - 1 for p in ps)
    g = phi // ord2mod(d, fac)
    if g == 1: return ('Q', g)
    if minus1_in_2(d, fac): return ('real', g)
    chars = []
    for k in range(1, len(ps) + 1):
        for S in itertools.combinations(ps, k):
            if math.prod(legendre(2, p) for p in S) == 1:
                disc = math.prod(p if p % 4 == 1 else -p for p in S)
                chars.append(disc)
    if g == 2:
        assert len(chars) == 1 and chars[0] < 0, (ps, chars)
        return ('imagquad', -chars[0])
    if g == 4 and len(chars) == 3:
        return ('biquad', sorted(-c for c in chars if c < 0))
    return ('other', g)

def rigid(field, t):
    kind = field[0]
    if kind in ('Q', 'real'): return True
    if kind == 'imagquad': return least_c(field[1], t) is None
    if kind == 'biquad':
        Ds = field[1]
        assert len(Ds) == 2
        # sufficient: both imaginary subfields have c0 > 2t (s.4: c0(F) | C_F, |C_F| <= 2t); else pattern test
        c0s = [least_c(D, 2 * t) for D in Ds]
        if all(c is None for c in c0s): return True
        # pattern test: Gamma = {1, a, b, m}, m = conj; F1 fixed by a, F2 by b = a m; c_m = -c_1, c_b = -c_a
        for c1 in range(-t, t + 1):
            for ca in range(-t, t + 1):
                if c1 == 0 and ca == 0: continue
                C1, C2 = c1 + ca, c1 - ca
                if all(C == 0 or (c0 is not None and C % c0 == 0) for C, c0 in zip((C1, C2), c0s)):
                    return False
        return True
    return False

def survey(t, deadline=600):
    a = 3 * 2 ** (t - 1); w0, w1 = a - 1, a + 1
    P = []
    for side, wv in ((0, w0), (1, w1)):
        fs = factor(wv)
        assert math.prod(p ** e for p, e in fs.items()) == wv
        for p, e in fs.items():
            assert proven_prime(p), p
            f = ord2p(p)
            P.append(dict(p=p, e=e, side=side, f=f, g=(p - 1) // f, cls=v2(f)))
    out = []
    # Lemma Q
    for j in sorted({d['cls'] for d in P if d['cls'] >= 1}):
        L = [d for d in P if d['cls'] == j]
        sides = {d['side'] for d in L}
        if sides == {0, 1}: out.append(f"Q: class {j} mixes"); break
        if sides == {1} and math.prod(d['p'] ** d['e'] for d in L) == w1: out.append(f"Q: class {j} = w1"); break
    # MR
    for d0 in [d for d in P if d['side'] == 0]:
        for d1 in [d for d in P if d['side'] == 1]:
            p, q = d0['p'], d1['p']
            Fp, Fq, Fpq = level_field([p], {}), level_field([q], {}), level_field([p, q], {})
            if rigid(Fp, t) and rigid(Fq, t) and rigid(Fpq, t):
                out.append(f"MR: {p} x {q} {Fp[0]}/{Fq[0]}/{Fpq[0]}"); break
        if out and out[-1].startswith("MR"): break
    # MR2q (gamma by brute force; only where feasible)
    for dr in [d for d in P if d['g'] == 1]:
        for ds in [d for d in P if d['side'] != dr['side'] and d['g'] == 2 and d['cls'] == 0]:
            r, s = dr['p'], ds['p']
            if math.gcd(r - 1, ds['f']) != 1: continue
            c0 = least_c(s, t)
            if c0 is None: out.append(f"MR2q: r={r} s={s} rigid"); continue
            if math.isqrt(4 ** (c0 + 1) // s) > 10 ** 7: continue
            gs = [(u, v) for (u, v) in gen_p2c(s, c0) if (u - 2 ** (c0 + 1)) % s == 0]
            assert gs
            u, v = gs[0]
            inv = pow(2 ** (c0 + 1), -1, r)
            rho = (u * inv % r, v * inv % r)
            x = (1, 0); hit = None
            for k in range(1, 2 * (t // c0) + 1):
                x = ((x[0] * rho[0] - s * x[1] * rho[1]) % r, (x[0] * rho[1] + x[1] * rho[0]) % r)
                if x == (r - 1, 0): hit = k; break
            if hit is None: out.append(f"MR2q: r={r} s={s} c0={c0} kmax={2 * (t // c0)}")
    return P, out

if __name__ == "__main__":
    lowprio()
    T0, T1 = int(sys.argv[1]), int(sys.argv[2])
    for t in range(T0, T1 + 1):
        t0 = time.time()
        P, out = survey(t)
        desc = " ".join(f"{d['p']}{'^' + str(d['e']) if d['e'] > 1 else ''}[w{d['side']} g{d['g']} c{d['cls']}]" for d in P)
        print(f"t={t}: {desc}\n   -> {'; '.join(out) if out else 'NOT CLOSED by Q/MR/MR2q'} ({time.time() - t0:.1f}s)", flush=True)
