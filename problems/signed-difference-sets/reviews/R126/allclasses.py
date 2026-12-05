"""All 3^9 - 1 sign choices up to negation, shift and multiplier: own orbit count, then each class's SDS system
from direct correlation (curvesys.py's fit), and the dimension census to compare with classify.out."""
import itertools, collections, sys, os, ctypes
import numpy as np
from fractions import Fraction as Fr
import curvesys as cs
if os.name == "nt":
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
def key(e):
    out = []
    for s in (1, -1):
        for k in (1, 3, 5, 7):
            for t in range(8):
                out.append(tuple(s * e[(k * i + t) % 8] for i in range(8)) + (s * e[8],))
    return max(out)
reps = sorted({key(e) for e in itertools.product((-1, 0, 1), repeat=9) if any(e)})
print("classes", len(reps))
primes = [p for p in range(17, 5000, 8) if all(p % q for q in range(2, int(p**.5) + 1))]
D = [cs.data(p) for p in primes]
print("primes", len(primes), [sum(d["case"] == c for d in D) for c in range(4)]); sys.stdout.flush()
census = collections.Counter(); curve = []
for e in reps:
    pat = "".join("-0+"[x + 1] for x in e[:8]) + "|" + "-0+"[e[8] + 1]
    L = [cs.lam(d, pat)[0] for d in D]
    for c in range(4):
        idx = [i for i, d in enumerate(D) if d["case"] == c]
        vec = lambda d: [Fr(d["X"]), Fr(d["A"]), Fr(d["Y"]), Fr(d["B"]), Fr(d["p"]), Fr(1)]
        chosen = []
        for i in idx:
            if len(cs.rref([vec(D[j]) for j in chosen + [i]], 6)[1]) == len(chosen) + 1: chosen.append(i)
            if len(chosen) == 6: break
        eqs = []
        for m in range(1, 8):
            coef = cs.solve_exact([vec(D[i]) for i in chosen], [Fr(64 * (L[i][m] - L[i][0])) for i in chosen])
            for i in idx: assert sum(a * b for a, b in zip(coef, vec(D[i]))) == 64 * (L[i][m] - L[i][0])
            eqs.append(coef)
        rows, piv, inc = cs.rref(eqs, 5)
        census["incons" if inc else 5 - len(piv)] += 1
print("census", dict(census))
