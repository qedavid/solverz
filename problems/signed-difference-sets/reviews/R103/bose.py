"""Bose's affine RDS {x in GF(q^2)* : Tr(x) = 1} as exponents of a primitive element, mod q^2 - 1."""
import itertools


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def prime_power(q):
    f = factor(q)
    if len(f) != 1:
        return None
    (p, m), = f.items()
    return p, m


def powers_of_x(p, poly):
    """poly: monic degree-d coefficients c0..c_{d-1} (x^d = -sum c_i x^i). Returns list of x^i as tuples
    until it cycles back to 1, or None if x is not primitive."""
    d = len(poly)
    order = p ** d - 1
    cur = tuple([1] + [0] * (d - 1))
    one = cur
    out = [cur]
    for i in range(1, order + 1):
        top = cur[-1]
        shifted = [0] + list(cur[:-1])
        cur = tuple((shifted[j] - top * poly[j]) % p for j in range(d))
        if cur == one:
            return out if i == order else None
        out.append(cur)
    return None


def primitive_powers(p, d):
    for coeffs in itertools.product(range(p), repeat=d):
        if coeffs[0] == 0:
            continue
        pw = powers_of_x(p, list(coeffs))
        if pw is not None:
            return pw
    raise ValueError


def bose_exponents(q):
    p, m = prime_power(q)
    pw = primitive_powers(p, 2 * m)
    V = q * q - 1
    assert len(pw) == V and len(set(pw)) == V
    one = pw[0]
    R = []
    for i in range(V):
        a, b = pw[i], pw[(i * q) % V]
        t = tuple((x + y) % p for x, y in zip(a, b))
        if t == one:
            R.append(i)
    assert len(R) == q
    return R


def affine_cyclic(q, n):
    """Project to Z_{n(q+1)}, N = (q+1) Z, translate to miss N. Returns (v, R, N) as int sets."""
    assert (q - 1) % n == 0
    v = n * (q + 1)
    R = sorted({i % v for i in bose_exponents(q)})
    assert len(R) == q
    hit = {r % (q + 1) for r in R}
    miss = [c for c in range(q + 1) if c not in hit]
    assert len(miss) == 1
    a = miss[0]
    R = sorted((r - a) % v for r in R)
    N = sorted(range(0, v, q + 1))
    assert not set(R) & set(N)
    return v, R, N
