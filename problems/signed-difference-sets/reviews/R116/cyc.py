"""Exact arithmetic for the refuter's checks (own code; nothing from scratch/twins).

Z[zeta_N], N in {7, 49}, as integer vectors of length N modulo x^N - 1; an element is zero in
Z[zeta_N] iff its vector is a multiple of Phi_N, i.e. constant on residues mod N/7.
"""
import numpy as np

P = 7
N2 = 49
QR7 = (1, 2, 4)


def mono(N, k, c=1):
    v = np.zeros(N, dtype=np.int64)
    v[k % N] = c
    return v


def mul(a, b):
    N = len(a)
    out = np.zeros(N, dtype=np.int64)
    for i, ai in enumerate(a):
        if ai:
            out += ai * np.roll(b, i)
    return out


def galois(a, t):
    """zeta -> zeta^t."""
    N = len(a)
    out = np.zeros(N, dtype=np.int64)
    for i, ai in enumerate(a):
        out[(i * t) % N] += ai
    return out


def conj(a):
    return galois(a, -1)


def is_zero(a):
    """True iff the vector represents 0 in Z[zeta_N] (N = 7 or 49)."""
    N = len(a)
    step = N // P  # residues mod 1 (N = 7) or mod 7 (N = 49)
    return all(len(set(a[r::step].tolist())) == 1 for r in range(step))


def equal(a, b):
    return is_zero(a - b)


def lift7(a):
    """Z[zeta_7] -> Z[zeta_49], zeta_7 = zeta_49^7."""
    out = np.zeros(N2, dtype=np.int64)
    for i, ai in enumerate(a):
        out[7 * i] = ai
    return out


def trace7(a):
    """Tr_{Q(zeta_7)/Q} of a length-7 vector: 7 c_0 - sum c."""
    return int(7 * a[0] - a.sum())


# beta = (1 + sqrt(-7))/2 = -(z^3 + z^5 + z^6), conj(beta) = -(z + z^2 + z^4)  (z = zeta_7)
BETA = np.array([0, 0, 0, -1, 0, -1, -1], dtype=np.int64)
BETAC = conj(BETA)
ONE = mono(7, 0)
TWO = mono(7, 0, 2)
assert equal(BETA + BETAC, ONE) and equal(mul(BETA, BETAC), TWO)
# sqrt(-7) = 2 beta - 1 squares to -7
G = 2 * BETA - ONE
assert equal(mul(G, G), mono(7, 0, -7))

UNITS196 = {  # the six u of step 1 (|u|^2 = 4)
    "+2": TWO, "-2": -TWO,
    "+b2": mul(BETA, BETA), "-b2": -mul(BETA, BETA),
    "+bc2": mul(BETAC, BETAC), "-bc2": -mul(BETAC, BETAC),
}
UNITS98 = {"+b": BETA, "-b": -BETA, "+bc": BETAC, "-bc": -BETAC}  # |u|^2 = 2 (n = 98)


def T(u):
    """T_u(t) = Tr_{Q(zeta_7)/Q}(u zeta_7^t), t = 0..6, exact."""
    return [trace7(mul(u, mono(7, t))) for t in range(7)]
