# Cross-check of Lemma Q against the exact quotient solver (which does not use Lemma Q):
# on the class quotient Z_q named by Lemma Q's verdict the solver must find 0 pairs when Q says dead (q cyclic/squarefree
# cases only), and exactly 1 pair (the rigid one) when Q says the class passes.
from quot import *
import math
for t in (3, 4, 5):
    for P in params(t):
        dead, info, f0, f1 = scq(P)
        for (j, sides, q) in info:
            if j == 0: continue
            fq = factor(q)
            if any(e > 1 for e in fq.values()) or q > 3000: continue      # squarefree q: Z_q is a quotient of every H
            res, inf = quotient_solutions(P, q)
            npairs = len(res[0])
            R = 2**t; w = P['w0']*P['w1']
            if len(sides) == 2: exp = 0
            elif sides == [0]: exp = 1 if q*R <= P['mp']*P['w0'] else 0
            else: exp = 1 if P['mm']*P['w1'] + R*q <= w else 0
            print(f"t={t} ({P['v']},{P['k']},{P['lam']}) class {j} sides {sides} q={q}: solver pairs={npairs}, Lemma Q predicts {exp}", "OK" if npairs == exp else "MISMATCH")
