"""Independent complement-positivity checker (O4). Own derivation, no code shared with transfer A/B.
D an SDS, sum s >= 0 (negate D otherwise), N = minus points (m = (k-s)/2), P = plus points (p = (k+s)/2), Z zeros.
X = G - D: X X^(-1) = n + mu G, mu = v - 2s + lam; for g != 0: a + 2b + 4c = mu with a = |Z cap (Z-g)|,
b = |Z cap (N-g)| + |N cap (Z-g)|, c = |N cap (N-g)|. Same for G + D with P, mu' = v + 2s + lam.
At an involution: a, c even, b = 2|Z cap (N-g)|."""
import math
from fractions import Fraction

def two_rank(shape):
    return sum(1 for a in shape if a % 2 == 0)

def params(v, k, lam):
    s2 = k - lam + lam * v
    if s2 < 0: return None
    s = math.isqrt(s2)
    if s * s != s2 or (k - s) % 2: return None
    return s

def side_rules(v, z, m, mu, inv):
    """Necessary conditions for one side (minus set of size m, zeros z, constant mu). Returns reason or None."""
    if mu < 0: return "mu<0"
    if v % 2 == 0 and inv == 0: raise ValueError
    # involution parity: a even, 2b = 4|..|, 4c, so mu even when an involution exists
    if inv > 0 and mu % 2: return "mu odd, involution exists"
    if inv == 0 and mu % 2 and z * (z - 1) < v - 1: return "mu odd: a_g odd at every g, z(z-1) < v-1"
    if m >= 1 and z >= 1 and mu < 2: return "zero next to minus needs mu>=2"
    # pair bound: c_g <= floor(mu/4), even at involutions
    q = mu // 4
    cap = q * (v - 1 - inv) + (q - (q % 2)) * inv
    if m * (m - 1) > cap: return "pairs: m(m-1)=%d > %d" % (m * (m - 1), cap)
    if inv > 0:
        J = v >> 0
        r2 = inv + 1                      # |G[2]|
        J = v // r2                       # number of cosets of G[2]
        a, b = divmod(m, J)
        ordered_min = J * a * (a - 1) + 2 * a * b   # min sum m_C(m_C-1) over cosets
        # each ordered pair in one coset differs by an involution; c_g <= 2*floor(mu/8)
        if ordered_min > inv * 2 * (mu // 8): return "coset pigeonhole (minus)"
        if mu % 4 == 2:
            # a_g = 2 mod 4 >= 2 at every involution: ordered zero pairs inside cosets >= 2*inv
            full, rest = divmod(z, r2)
            best = full * r2 * (r2 - 1) + rest * (rest - 1)
            if best < 2 * inv: return "involutions need zero pairs"
    return None

def kill(v, k, lam, shape):
    s = params(v, k, lam)
    if s is None: return "params"
    z = v - k; m = (k - s) // 2; p = (k + s) // 2
    inv = 2 ** two_rank(shape) - 1
    r = side_rules(v, z, m, v - 2 * s + lam, inv)
    if r: return "N: " + r
    r = side_rules(v, z, p, v + 2 * s + lam, inv)
    if r: return "P: " + r
    return None
