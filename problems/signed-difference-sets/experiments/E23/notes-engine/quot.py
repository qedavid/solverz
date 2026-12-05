# Exact test on a cyclic quotient Z_q of H (q | exp H), using Lemma M (notes.md):
# the contractions a = D_0-bar, b = D_1-bar are constant on the orbits of x -> 2x on Z_q, have entries in [0, w/q],
# sums |D_0|, |D_1|, and  W = a - b,  X = a + b  satisfy  WW* = n,  XX* = n + 2*lam*(w/q)*Z_q.
# Enumeration: W by its orbit vector on the ellipsoid sum |O| w_O^2 = n; X = Y + c with c = round(k/q) and
# sum |O| y_O^2 = n(1-1/q) + (k-cq)^2/q; then pair (parity, bounds). Complete for the quotient: no heuristics.
import sys, math, itertools
from lnt import *
from survey import params, scq

def orbits2(q):
    seen = [False]*q; orbs = []
    for x in range(q):
        if not seen[x]:
            o = []; y = x
            while not seen[y]:
                seen[y] = True; o.append(y); y = 2*y % q
            orbs.append(o)
    return orbs

def enum_vectors(sizes, T1, T2, limit=None):
    """all integer v with sum s_i v_i = T1 and sum s_i v_i^2 = T2. sizes sorted descending is best."""
    r = len(sizes)
    suf = [0]*(r+1)
    for i in range(r-1, -1, -1): suf[i] = suf[i+1] + sizes[i]
    out = []; v = [0]*r
    def rec(i, t1, t2):
        if limit is not None and len(out) >= limit: return
        if i == r:
            if t1 == 0 and t2 == 0: out.append(tuple(v))
            return
        # Cauchy-Schwarz on the rest: t1^2 <= suf[i]*t2
        if t2 < 0 or t1*t1 > suf[i]*t2: return
        s = sizes[i]
        m = math.isqrt(t2 // s)
        for x in range(-m, m+1):
            v[i] = x
            rec(i+1, t1 - s*x, t2 - s*x*x)
        v[i] = 0
    rec(0, T1, T2)
    return out

def autocorr_ok(q, orbs, vec, n, mu):
    f = [0]*q
    for o, val in zip(orbs, vec):
        for x in o: f[x] = val
    for o in orbs:
        g = o[0]
        s = 0
        for x in range(q):
            fx = f[x]
            if fx: s += fx * f[(x+g) % q]
        if s != (n if g == 0 else 0) + mu: return False
    return True

def quotient_solutions(P, q, verbose=False, cap=5_000_000):
    """all (a,b) orbit vectors on Z_q. Returns (list, info) ; list None if capped."""
    t, w0, w1, k, lam, mp, mm = P['t'], P['w0'], P['w1'], P['k'], P['lam'], P['mp'], P['mm']
    n = 4**t; R = 2**t; w = w0*w1
    assert w % q == 0
    N = w // q
    orbs = orbits2(q)
    orbs.sort(key=lambda o: -len(o))
    sizes = [len(o) for o in orbs]
    Ws = enum_vectors(sizes, R, n, limit=cap)
    if len(Ws) >= cap: return None, "W cap"
    Ws = [v for v in Ws if autocorr_ok(q, orbs, v, n, 0)]
    c = (2*k + q) // (2*q)            # round(k/q)
    T1 = k - c*q
    T2n = n*(q-1) + T1*T1
    assert T2n % q == 0
    T2 = T2n // q
    mu = (T1*T1 - n)
    assert mu % q == 0
    mu //= q
    Ys = enum_vectors(sizes, T1, T2, limit=cap)
    if len(Ys) >= cap: return None, "Y cap"
    Ys = [v for v in Ys if autocorr_ok(q, orbs, v, n, mu)]
    sols = []
    for Wv in Ws:
        for Yv in Ys:
            ok = True
            a = []; b = []
            for wv, yv in zip(Wv, Yv):
                x = yv + c
                if (x - wv) % 2: ok = False; break
                a0 = (x + wv)//2; b0 = (x - wv)//2
                if a0 < 0 or b0 < 0 or a0 > N or b0 > N: ok = False; break
                a.append(a0); b.append(b0)
            if ok: sols.append((tuple(a), tuple(b)))
    info = f"q={q} orbits={len(orbs)} sizes={sorted(set(sizes))} #W={len(Ws)} #Y={len(Ys)} #pairs={len(sols)}"
    if verbose: print("     ", info)
    return (sols, orbs), info

if __name__ == "__main__":
    T0 = int(sys.argv[1]); T1 = int(sys.argv[2])
    maxorb = int(sys.argv[3]) if len(sys.argv) > 3 else 14
    for t in range(T0, T1+1):
        for P in params(t):
            dead, info, f0, f1 = scq(P)
            if dead: continue
            w = P['w0']*P['w1']
            print(f"t={t} (v,k,lam)=({P['v']},{P['k']},{P['lam']}) mp={P['mp']} mm={P['mm']} w0={f0} w1={f1}", flush=True)
            verdict = "passes all tested quotients"
            fw = factor(w)
            # cyclic quotients: all divisors q > 1 of rad-type exp (we use the cyclic group Z_w's divisors that
            # divide the squarefree part times full prime powers; q must divide exp(H): for safety use q | rad(w)
            # (valid for every abelian H of order w) and separately q | w (valid for cyclic H only).
            rad = 1
            for p in fw: rad *= p
            for q in divisors(w):
                if q == 1: continue
                norb = len(orbits2(q))
                if norb > maxorb: continue
                scope = "all H" if rad % q == 0 else "H with Z_q quotient only"
                res, inf = quotient_solutions(P, q)
                if res is None:
                    print(f"      q={q}: capped ({inf})"); continue
                print(f"      [{scope}] {inf}", flush=True)
                if len(res[0]) == 0 and scope == "all H":
                    verdict = f"DEAD in every abelian group (quotient Z_{q})"; break
                if len(res[0]) == 0:
                    verdict = f"dead when H has a quotient Z_{q}"
            print(f"   => {verdict}", flush=True)
