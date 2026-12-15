# Independent recomputation of the Lemma Q + OU table (notes.md section 4b): parameter sets, abelian groups H,
# groups passing Q + OU, per t. Own code throughout (rlib.family, own order, own group enumeration).
import sys, math
from fractions import Fraction
from rlib import factorize, divisors_of, family

def order2_prime_power(p, a):
    # order of 2 modulo p^a via the factorisation of phi
    m = p**a
    phi = (p - 1) * p**(a - 1)
    o = phi
    for q in factorize(phi):
        while o % q == 0 and pow(2, o // q, m) == 1:
            o //= q
    return o

def order2(d):
    o = 1
    for p, a in factorize(d).items():
        x = order2_prime_power(p, a)
        o = o * x // math.gcd(o, x)
    return o

def v2(x):
    c = 0
    while x % 2 == 0:
        x //= 2; c += 1
    return c

def partitions(e, mx=None):
    if mx is None: mx = e
    if e == 0:
        yield (); return
    for i in range(min(e, mx), 0, -1):
        for r in partitions(e - i, i):
            yield (i,) + r

def groups_of_order(w):
    gs = [dict()]
    for p, e in factorize(w).items():
        gs = [{**g, p: pt} for g in gs for pt in partitions(e)]
    return gs

def lemma_Q(P):
    # None if it passes, else the reason
    R, w, w0, w1, d0, d1 = P["R"], P["w"], P["w0"], P["w1"], P["d0"], P["d1"]
    cls = {}
    for p, e in factorize(w).items():
        c = v2(order2_prime_power(p, 1))
        if c >= 1: cls.setdefault(c, []).append(p**e)
    for c, parts in sorted(cls.items()):
        q = math.prod(parts)
        in0, in1 = (w0 % q == 0), (w1 % q == 0)
        if not (in0 or in1): return f"class {c} (q={q}) splits between w0 and w1"
        if in0 and q * R > d0: return f"class {c} (q={q}) in H0: D1-bar(0) = {Fraction(d0, q) - R} < 0"
        if in1 and d1 + R * q > w: return f"class {c} (q={q}) in H1: D0-bar(0) = {Fraction(d1, q) + R} > {Fraction(w, q)}"
    return None

def size_torsion(g, d):
    # |H[d]| for H = prod_p prod_l Z_{p^l}
    s = 1
    for p, pt in g.items():
        c = 0
        while d % p**(c + 1) == 0: c += 1
        for l in pt: s *= p**min(l, c)
    return s

def lemma_OU(P, g, stats=None):
    # None if it passes; else reason. Both versions (D with parts A,B,C; complement with A,B,E).
    n, R, w, k, m = P["n"], P["R"], P["w"], P["k"], P["m"]
    e = math.prod(p**pt[0] for p, pt in g.items())
    oe = order2(e)
    A = (n + R) // 2
    for (third, total, name) in ((m, k, "D"), (w - n - m, 2 * w - k, "complement")):
        M = max(A, third)
        if oe <= M: continue
        good = [d for d in divisors_of(e) if order2(d) <= M]
        mx = [d for d in good if not any(d2 != d and d2 % d == 0 for d2 in good)]
        bound = Fraction(0)
        for d in mx:
            I = w // size_torsion(g, d)
            assert I > 1
            bound += Fraction(total, I) + R * (1 - Fraction(1, I))
        if bound < total:
            return f"OU({name}): ord_e(2)={oe} > {M}"
        if stats is not None: stats.append((P["v"], P["k"], P["lam"], gname(g), name, oe, M, float(bound), total))
    return None

def gname(g):
    return " x ".join(f"Z_{p**l}" for p, pt in g.items() for l in pt)

if __name__ == "__main__":
    T0, T1 = int(sys.argv[1]), int(sys.argv[2])
    show = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    for t in range(T0, T1 + 1):
        fam = family(t)
        ngroups = 0; passQ = []; alive = []; exc = []
        for P in fam:
            # Lemma P closed formulas against the gcd-derived w0, w1
            mp, mm = math.gcd(P["m"], 2**t + 1), math.gcd(P["m"], 2**t - 1)
            assert mp * mm == P["m"]
            assert P["w0"] == 2**(t - 1) * ((2**t + 1) // mp) + mm and P["w1"] == 2**(t - 1) * ((2**t - 1) // mm) + mp
            assert P["d0"] == mp * P["w0"] and P["d1"] == mm * P["w1"]
            gs = groups_of_order(P["w"])
            ngroups += len(gs)
            if lemma_Q(P) is not None: continue
            passQ.append(P)
            for g in gs:
                if lemma_OU(P, g, exc) is None:
                    alive.append((P, g))
        sets_alive = sorted({(P["v"], P["k"], P["lam"]) for P, g in alive})
        print(f"t={t}: {len(fam)} parameter sets, {ngroups} groups; pass Q: {len(passQ)} sets; "
              f"pass Q+OU: {len(alive)} groups, {len(sets_alive)} sets; OU exceptions used: {len(exc)}", flush=True)
        if t <= show:
            for P in fam:
                print(f"     ({P['v']},{P['k']},{P['lam']}) w0={factorize(P['w0'])} w1={factorize(P['w1'])}: Q -> {lemma_Q(P) or 'passes'}")
            for P, g in alive:
                print(f"     ALIVE ({P['v']},{P['k']},{P['lam']}) H = {gname(g)}")
        for x in exc:
            print(f"     OU exception (ord > M but the inequality holds): {x}")
