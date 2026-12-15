"""List W2-hypothesis parameter sets on small odd abelian groups (killed / allowed)."""
import math
from h97_rules import *

def groups(v):
    # abelian groups of order v as tuples of invariant factors (only for v <= 81, via primary parts)
    f = factor(v)
    def parts(e):
        if e == 0:
            yield ()
            return
        def rec(e, mx):
            if e == 0:
                yield ()
                return
            for a in range(min(e, mx), 0, -1):
                for rest in rec(e - a, a):
                    yield (a,) + rest
        yield from rec(e, e)
    out = [[]]
    for p, e in f.items():
        out = [o + [tuple(p ** a for a in pa)] for o in out for pa in parts(e)]
    res = []
    for o in out:
        # combine primary components into a shape (just list all prime-power cyclic factors)
        res.append(tuple(sorted(x for t in o for x in t)))
    return res

for v in range(3, 60, 2):
    for shape in groups(v):
        for k in range(1, v + 1):
            for lam in range(-k, k + 1):
                n = k - lam
                s2 = n + lam * v
                if s2 < 0:
                    continue
                s = math.isqrt(s2)
                if s * s != s2 or s > k or (k - s) % 2:
                    continue
                ok, why = w2_hyp(v, n, shape)
                if ok:
                    print(v, shape, (k, lam), "n", n, "s", s, "KILLED" if k not in ((v-1)//2, (v+1)//2) else "allowed")
