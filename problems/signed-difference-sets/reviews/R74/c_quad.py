"""C3, channels of order >= 4: for unitary y0 != y' in F2[Z_q] (2 primitive mod q), the unitary u with u + (y0 + y')
unitary are exactly {y0, y'}."""
from c_alg_lib import mul, inv, unitary
for q in (3, 5, 11, 13):
    Ug = unitary(q); Us = set(Ug); bad = 0
    for y0 in Ug:
        for y1 in Ug:
            if y1 == y0: continue
            l = y0 ^ y1
            S = {u for u in Ug if (u ^ l) in Us}
            if S != {y0, y1}: bad += 1
    print("q", q, "pairs", len(Ug) * (len(Ug) - 1), "violations", bad)
