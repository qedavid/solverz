"""H98 refuter: independent core for rational PDS / one-zero SDS checks (exact integers).
G = prod Z_a (shape), elements as tuples; characters chi_y(x) = zeta_e^<x,y>, <x,y> = sum x_i y_i (e/a_i) mod e."""
import itertools, math, cmath

def elements(shape):
    return [tuple(x) for x in itertools.product(*[range(a) for a in shape])]

def add(x, y, shape): return tuple((a + b) % m for a, b, m in zip(x, y, shape))
def neg(x, shape): return tuple((-a) % m for a, m in zip(x, shape))
def mul(t, x, shape): return tuple((t * a) % m for a, m in zip(x, shape))

def order(x, shape):
    o = 1
    for a, m in zip(x, shape): o = math.lcm(o, m // math.gcd(a, m))
    return o

def exponent(shape): return math.lcm(*shape)

def units(e): return [t for t in range(1, e + 1) if math.gcd(t, e) == 1] if e > 1 else [1]

def rational_classes(shape):
    """orbits of x -> t x, t a unit mod exp G; returns list of sorted tuples (0 first)."""
    e = exponent(shape); U = units(e); seen = set(); out = []
    for x in elements(shape):
        if x in seen: continue
        orb = sorted({mul(t, x, shape) for t in U}); seen.update(orb); out.append(tuple(orb))
    return out

def pair(x, y, shape):
    e = exponent(shape)
    return sum(a * b * (e // m) for a, b, m in zip(x, y, shape)) % e

def mobius(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            r = -r
        p += 1
    return -r if n > 1 else r

def phi(n): return sum(1 for t in range(1, n + 1) if math.gcd(t, n) == 1)

def class_char_value(cls, y, shape):
    """exact sum_{x in cls} chi_y(x) = |cls| mu(d)/phi(d), d = order of chi_y(x0)."""
    e = exponent(shape); j = pair(cls[0], y, shape); d = e // math.gcd(e, j)
    num = len(cls) * mobius(d)
    assert num % phi(d) == 0
    return num // phi(d)

def class_char_value_float(cls, y, shape):
    e = exponent(shape)
    return sum(cmath.exp(2j * math.pi * pair(x, y, shape) / e) for x in cls)

def char_matrix(shape):
    """rows: nontrivial character classes (by rep y), cols: nonzero element classes. Exact ints."""
    cl = rational_classes(shape)
    zero = tuple(0 for _ in shape)
    xc = [c for c in cl if c[0] != zero or len(c) > 1]
    xc = [c for c in cl if c != (zero,)]
    yc = xc  # dual group identified with G via the pairing
    A = [[class_char_value(c, ycl[0], shape) for c in xc] for ycl in yc]
    return xc, yc, A

def pds_check(N, shape, k, lam, mu):
    """direct: N = -N, 0 not in N, |N| = k, N*N = k at 0, lam on N, mu off N (g != 0)."""
    Ns = set(N); zero = tuple(0 for _ in shape)
    if zero in Ns or len(Ns) != k: return False
    if any(neg(x, shape) not in Ns for x in Ns): return False
    cnt = {}
    for a in Ns:
        for b in Ns:
            g = add(a, neg(b, shape), shape); cnt[g] = cnt.get(g, 0) + 1
    for g in elements(shape):
        if g == zero:
            if cnt.get(g, 0) != k: return False
        elif cnt.get(g, 0) != (lam if g in Ns else mu): return False
    return True

def sds_check(D, shape, k, lam):
    """direct: D dict element -> {0,+1,-1}; sum_x D(x) D(x+g) = k (g = 0), lam (g != 0)."""
    E = elements(shape); zero = tuple(0 for _ in shape)
    if sum(1 for x in E if D[x] != 0) != k: return False
    for g in E:
        t = sum(D[x] * D[add(x, g, shape)] for x in E)
        if t != (k if g == zero else lam): return False
    return True
