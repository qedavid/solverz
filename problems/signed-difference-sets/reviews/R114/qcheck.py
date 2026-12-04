# Lemma Q against the exact solver (rlib; it does not use Lemma Q): on each class quotient Z_q (q squarefree,
# so Z_q is a quotient of every H) the solver must find 0 pairs where Q says dead and exactly the rigid pair otherwise.
import math
from rlib import *
from table import order2_prime_power, v2

for t in (2, 3, 4, 5):
    for P in family(t):
        R, w, w0, w1, d0, d1 = P["R"], P["w"], P["w0"], P["w1"], P["d0"], P["d1"]
        cls = {}
        for p, e in factorize(w).items():
            c = v2(order2_prime_power(p, 1))
            if c >= 1: cls.setdefault(c, []).append((p, e))
        for c, lst in sorted(cls.items()):
            if any(e > 1 for p, e in lst): continue
            q = math.prod(p for p, e in lst)
            if q > 2500: continue
            in0, in1 = w0 % q == 0, w1 % q == 0
            if not (in0 or in1): pred = None
            elif in0: pred = None if q * R > d0 else ("H0", d0 // q)
            else: pred = None if d1 + R * q > w else ("H1", d1 // q)
            G, Ws, Xs, sols = pairs_on(P, [q], verbose=False)
            if pred is None:
                ok = len(sols) == 0
            else:
                side, c0 = pred
                a_exp = tuple(c0 + (R if (i == 0 and side == "H1") else 0) for i in range(len(G.sizes)))
                b_exp = tuple(c0 - (R if (i == 0 and side == "H0") else 0) for i in range(len(G.sizes)))
                ok = sols == [(a_exp, b_exp)]
            print(f"t={t} ({P['v']},{P['k']},{P['lam']}) class {c} q={q}: Q predicts {'dead' if pred is None else 'rigid pair, ' + pred[0]}; solver pairs={len(sols)} -> {'OK' if ok else 'MISMATCH'}", flush=True)
