# Survey 2: per abelian group H. Tests (notes.md): SCQ (Lemma Q, parameter level) and OU (Lemmas O + U').
# OU: parts A, B, C (or A, B, E for the complement) are unions of 2-orbits; an element of order d has an orbit of
# size ord_d(2); so supp X (or supp of the complement's X) lies in the union of H[d], d maximal with
# ord_d(2) <= M. Lemma U': X(K) <= k/I + 2^t (1 - 1/I) for a subgroup K of index I. If the H[d] are proper:
# need k <= sum_d X(H[d]).
import sys, math
from fractions import Fraction
from lnt import *
from survey import params, scq

def group_types(w):
    """abelian groups of order w: dict p -> partition (list of exponents)"""
    def parts(e, mx=None):
        if mx is None: mx = e
        if e == 0: yield []; return
        for i in range(min(e, mx), 0, -1):
            for r in parts(e - i, i): yield [i] + r
    res = [dict()]
    for p, e in factor(w).items():
        res = [{**g, p: pt} for g in res for pt in parts(e)]
    return res

def exp_of(g):
    e = 1
    for p, pt in g.items(): e *= p**pt[0]
    return e

def size_Hd(g, d):
    s = 1
    for p, pt in g.items():
        c = 0
        while d % p**(c+1) == 0: c += 1
        for l in pt: s *= p**min(l, c)
    return s

_ordcache = {}
def ord2(d):
    if d == 1: return 1
    if d not in _ordcache: _ordcache[d] = order(2, d)
    return _ordcache[d]

def ou_test(P, g):
    """returns None if passes, else reason. Applies to D (parts A,B,C; total k) and to the complement (A,B,E)."""
    t, w0, w1, k, m = P['t'], P['w0'], P['w1'], P['k'], P['m']
    n = 4**t; R = 2**t; w = w0*w1
    e = exp_of(g)
    sizeA = (n + R)//2
    for (third, total, name) in ((m, k, "D"), (w - n - m, 2*w - k, "complement")):
        M = max(sizeA, third)
        if ord2(e) <= M: continue
        good = [d for d in divisors(e) if ord2(d) <= M]
        mx = [d for d in good if not any(d2 != d and d2 % d == 0 for d2 in good)]
        bound = Fraction(0)
        for d in mx:
            I = w // size_Hd(g, d)
            bound += Fraction(total, I) + R*(1 - Fraction(1, I))
        if bound < total:
            return f"OU on {name}: ord_exp(2)={ord2(e)} > M={M}; union of {len(mx)} proper subgroups holds <= {float(bound):.1f} < {total}"
    return None

def gname(g):
    return " x ".join("Z" + str(p**l) for p, pt in g.items() for l in pt)

if __name__ == "__main__":
    T0 = int(sys.argv[1]); T1 = int(sys.argv[2])
    quiet = len(sys.argv) > 3
    tot_groups = 0; surv_groups = 0
    for t in range(T0, T1+1):
        nps = 0; alive = []; ngr = 0
        for P in params(t):
            nps += 1
            w = P['w0']*P['w1']
            dead, info, f0, f1 = scq(P)
            groups = group_types(w)
            ngr += len(groups)
            if dead: continue
            for g in groups:
                r = ou_test(P, g)
                if r is None:
                    alive.append((P, g, info))
        tot_groups += ngr; surv_groups += len(alive)
        print(f"t={t}: {nps} parameter sets, {ngr} groups H; {len(alive)} groups survive SCQ+OU", flush=True)
        if not quiet:
            for P, g, info in alive:
                e = exp_of(g)
                print(f"    (v,k,lam)=({P['v']},{P['k']},{P['lam']}) mp={P['mp']} mm={P['mm']} H={gname(g)} "
                      f"ord_exp(2)={ord2(e)} M={max((4**t+2**t)//2, min(P['m'], P['w0']*P['w1']-4**t-P['m']))} classes={info}")
    print(f"total groups {tot_groups}, survive {surv_groups}")
