# Survey of the LMS p = 2 family: n = 4^t, lambda = 2m, m = mp*mm, mp | 2^t+1, mm | 2^t-1.
# G = Z_2 x H, |H| = w = w0*w1, w0 = 2^(t-1)*(2^t+1)/mp + mm, w1 = 2^(t-1)*(2^t-1)/mm + mp,
# |D_0| = mp*w0, |D_1| = mm*w1 (notes.md, Lemma P).
# Test SCQ (notes.md, Lemma Q): for each class j >= 1 (primes p | w with v2(ord_p(2)) = j), q_j = j-part of w:
#   mixed (primes of w0 and of w1 in one class)  -> dead
#   q_j | w0: need q_j <= mp*w0/2^t              -> else dead
#   q_j | w1: need mm*w1 + 2^t*q_j <= w          -> else dead
import sys
import math
from lnt import *

def params(t):
    out = []
    for mp in divisors(2**t + 1):
        for mm in divisors(2**t - 1):
            up, um = (2**t + 1)//mp, (2**t - 1)//mm
            w0 = 2**(t-1)*up + mm; w1 = 2**(t-1)*um + mp
            m = mp*mm; n = 4**t; lam = 2*m; k = n + lam; v = 2*w0*w1
            assert (v - 1)*lam == k*(k - 1), (t, mp, mm)
            assert mp*w0 - mm*w1 == 2**t and mp*w0 + mm*w1 == k
            assert math.gcd(w0, w1) == 1 and w0 % 2 == 1 and w1 % 2 == 1
            out.append(dict(t=t, mp=mp, mm=mm, m=m, w0=w0, w1=w1, v=v, k=k, lam=lam))
    return out

def scq(P):
    """returns (verdict, detail)."""
    t, mp, mm, w0, w1 = P['t'], P['mp'], P['mm'], P['w0'], P['w1']
    R = 2**t; w = w0*w1
    f0, f1 = factor(w0), factor(w1)
    classes = {}
    for side, f in ((0, f0), (1, f1)):
        for p, e in f.items():
            classes.setdefault(cls(p), []).append((side, p, e))
    info = []
    dead = None
    for j, lst in sorted(classes.items()):
        q = 1
        for (_, p, e) in lst: q *= p**e
        sides = {s for (s, _, _) in lst}
        info.append((j, sorted(sides), q))
        if j == 0: continue
        if len(sides) == 2:
            dead = dead or f"class {j} mixes w0 and w1"
        elif sides == {0}:
            if q * R > mp*w0: dead = dead or f"class {j} in H0: q={q} > mp*w0/2^t={mp*w0/R:.2f}"
        else:
            if mm*w1 + R*q > w: dead = dead or f"class {j} in H1: too large"
    return dead, info, f0, f1

if __name__ == "__main__":
    T0 = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    T1 = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    tot = surv = 0
    for t in range(T0, T1 + 1):
        ps = params(t)
        alive = []
        for P in ps:
            dead, info, f0, f1 = scq(P)
            tot += 1
            if not dead:
                surv += 1; alive.append((P, info, f0, f1))
        print(f"t={t} n=4^{t}: {len(ps)} parameter sets, {len(alive)} survive SCQ")
        for P, info, f0, f1 in alive:
            fs = lambda f: "*".join(f"{p}^{e}" if e > 1 else str(p) for p, e in f.items())
            print(f"   (v,k,lam)=({P['v']},{P['k']},{P['lam']}) mp={P['mp']} mm={P['mm']} "
                  f"w0={P['w0']}={fs(f0)} w1={P['w1']}={fs(f1)}  classes(j,sides,q)={info}")
    print(f"total {tot}, survive {surv}")
