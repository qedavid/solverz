# The normal form used by the yield filter, derived from Thm 3.4 (see validation.md, step 1):
# chi of prime order p on U, m = lcm(p, expV), e2 = 2-part of expV,
# T2 = {t admissible mod m, t = 1 mod p, t = 1 mod e2}; if some t0 in T2 has gcd(t0 - 1, expV / e2) = 1,
# a translate of X is fixed by T3 = {t^e2 : t in T2}: constant on the T3-orbits of V.
import math
from chan import reduce

def normal_group(sp, p):
    m, T = sp.admissible(p)
    e2 = 1
    while (sp.expV // e2) % 2 == 0: e2 *= 2
    odd = sp.expV // e2
    T2 = [t for t in T if t % p == 1 and t % e2 == 1]
    if not any(math.gcd(t - 1, odd) == 1 for t in T2): return None
    return sorted({pow(t, e2, sp.expV) for t in T2})

def orbits(sp, T3):
    seen, out = set(), []
    for h in sp.velems:
        if h in seen: continue
        o = sorted({tuple(x * t % a for x, a in zip(h, sp.vinv)) for t in T3})
        seen.update(o); out.append(o)
    return out

def orbit_constant_translate(sp, X, p, T3):
    Xr = {h: reduce(a, p) for h, a in X.items()}
    zero = reduce([0] * p, p)
    orbs = orbits(sp, T3)
    for g in sp.velems:
        ok = True
        for o in orbs:
            vals = {Xr.get(tuple((x - y) % a for x, y, a in zip(h, g, sp.vinv)), zero) for h in o}
            if len(vals) > 1: ok = False; break
        if ok: return True
    return False

# General form, no normalisation needed (validation.md step 1): for chi of prime order p and ONE admissible t = 1 mod p,
# X^(t) = g X for some g in V (the unit is 1 by the trivial character of V), i.e. X_h = X_(t h - g) for all h.
# Translating X moves g by (t - 1)V; relabelling V by a unit s moves g to g / s. So g runs over
# V / (t - 1)V up to units, and X is constant on the orbits of the affine map h -> t h - g.
def t1_group(sp, p):
    m, T = sp.admissible(p)
    return sorted({t % sp.expV for t in T if t % p == 1} - {1 % sp.expV})

def translate_classes(sp, t):
    mods = [math.gcd(t - 1, a) for a in sp.vinv]          # (t-1) Z_a = gcd(t-1, a) Z_a
    units = [s for s in range(1, sp.expV + 1) if math.gcd(s, sp.expV) == 1]
    seen, reps = set(), []
    import itertools
    for g in itertools.product(*[range(d) for d in mods]):
        if g in seen: continue
        reps.append(g)
        for s in units: seen.add(tuple(gi * s % d for gi, d in zip(g, mods)))
    return reps

def affine_orbits(sp, t, g):
    seen, out = set(), []
    for h in sp.velems:
        if h in seen: continue
        o, y = [], h
        while y not in seen:
            seen.add(y); o.append(y)
            y = tuple((t * yi - gi) % a for yi, gi, a in zip(y, g, sp.vinv))
        out.append(o)
    return out

def best_t(sp, p, cap=60):
    """The t whose worst translate class has the fewest orbits. Returns (t, [(g, orbits)]) or None."""
    best = None
    for t in t1_group(sp, p)[:cap]:
        cls = [(g, affine_orbits(sp, t, g)) for g in translate_classes(sp, t)]
        score = (max(len(o) for g, o in cls), len(cls))
        if best is None or score < best[0]: best = (score, t, cls)
    return None if best is None else (best[1], best[2])
