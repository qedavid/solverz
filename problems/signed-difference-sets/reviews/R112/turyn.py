"""Classical Turyn self-conjugacy bound on quotients (DS form): D a (v,k,lam) DS in G, H = G/U with p not dividing |H|,
p self-conjugate mod exp(H), p^(2j) | n: coefficients of the image lie in [0, |U|] and are congruent mod p^j, so
p^j > |U| is impossible. Independent code (own divisor/self-conjugacy routines)."""
import itertools, math, sys
sys.path.insert(0, "."); from fac import factorint
def divisors(m):
    out = [1]
    for p, e in factorint(m).items(): out = [d * p**i for d in out for i in range(e + 1)]
    return out
def selfconj(p, m):
    """p self-conjugate mod m (p prime to m): some p^i = -1 mod m (m <= 2: always)."""
    if m <= 2: return True
    x = p % m
    for _ in range(m):
        if x == m - 1: return True
        x = x * p % m
        if x == p % m: return False
    return False
def turyn_ds(v, k, lam, ms, signed=False):
    n = k - lam
    for p, e in factorint(n).items():
        j = e // 2
        if j == 0: continue
        q = p**j
        # best quotient for this p: largest H with p not dividing |H| and p self-conjugate mod exp(H)
        for ds in itertools.product(*[[d for d in divisors(m) if d % p] for m in ms]):
            h = math.prod(ds)
            if h == 1: continue
            c = v // h
            if (2 * c if signed else c) < q and selfconj(p, math.lcm(*ds)):
                return (p, j, ds)
    return None
