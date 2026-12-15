"""Lane 1 helper: group ring checks for signed difference sets on finite abelian groups.
A group is a tuple of moduli; an element of Z[G] is a dict {tuple: int}."""
import itertools
from fractions import Fraction

def elements(mods):
    return list(itertools.product(*[range(m) for m in mods]))

def add(x, y, mods):
    return tuple((a + b) % m for a, b, m in zip(x, y, mods))

def neg(x, mods):
    return tuple((-a) % m for a, m in zip(x, mods))

def autocorr(D, mods):
    """coefficients of D D^(-1): c(g) = sum_x D(x+g) D(x)."""
    G = elements(mods)
    out = {}
    for g in G:
        out[g] = sum(D.get(add(x, g, mods), 0) * D.get(x, 0) for x in G)
    return out

def sds_params(D, mods):
    """Return (v,k,lambda) if D is a signed difference set, else None."""
    G = elements(mods)
    if any(c not in (-1, 0, 1) for c in D.values()):
        return None
    ac = autocorr(D, mods)
    zero = tuple(0 for _ in mods)
    lams = {ac[g] for g in G if g != zero}
    if len(lams) > 1:
        return None
    lam = lams.pop() if lams else 0
    k = ac[zero]
    return (len(G), k, lam)

def mul(A, B, mods):
    out = {}
    for x, a in A.items():
        for y, b in B.items():
            z = add(x, y, mods)
            out[z] = out.get(z, 0) + a * b
    return {z: c for z, c in out.items() if c}

def coset(sub_gen, shift, mods):
    """the coset shift + <sub_gen> as a dict"""
    out = {}
    x = tuple(0 for _ in mods)
    while True:
        out[add(x, shift, mods)] = 1
        x = add(x, sub_gen, mods)
        if all(a == 0 for a in x):
            break
    return out

def lin(*terms):
    out = {}
    for c, A in terms:
        for x, a in A.items():
            out[x] = out.get(x, 0) + c * a
    return {x: a for x, a in out.items() if a}
