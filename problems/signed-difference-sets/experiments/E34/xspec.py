"""E34, second list engine: the structure round's spectral list builder (engine/spec4.py, an unchanged copy) with every
floating-point step replaced, for the orders where xenum's orbit search runs out of time.

spec4 finds each X from its character values: alpha = psi(X) lies in a lattice of Z[zeta_M] with alpha conj(alpha) = n.
Replaced here:
- spec4.norm_solutions / full_solutions (latmin3.exe: float LLL and float Fincke-Pohst with slack) -> R54's exact
  engine (engine/xeng.py, an unchanged copy of reviews/R54/xeng.py: integer lattices, Fincke-Pohst on the integral
  LDL^T form; floats only choose LLL row operations);
- spec4.fibre_supp for a non-prime-power u (complex floats, slack 1e-6) -> xlists.abs2_vs (certified fixed point with
  an exact equality fallback);
- spec4.exact_ok (FFT, rounding) -> exact integer autocorrelation.
Everything else in spec4.spectral_setup and channel_list_spec is integer arithmetic.
"""
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "engine"))
import join as J  # noqa: E402
import spec4 as S  # noqa: E402
import xeng  # noqa: E402

import xlists as XL  # noqa: E402


def exact_norm(M, n, Bas, deadline, st):
    xeng.DEADLINE = deadline
    try:
        sols = xeng.solve_in_lattice(M, n, [[int(x) for x in b] for b in Bas], xeng.Stats())
    except (xeng.Timeout, xeng.Cap) as e:
        raise J.Cut(f"xeng {type(e).__name__}")
    return np.array(sorted(sols), dtype=np.int64).reshape(-1, J.phi(M))


_FULL = {}


def exact_full(M, n, deadline, st):
    if (M, n) not in _FULL:
        xeng.DEADLINE = deadline
        try:
            sols = xeng.full_list(M, n, xeng.Stats())
        except (xeng.Timeout, xeng.Cap) as e:
            raise J.Cut(f"xeng {type(e).__name__}")
        _FULL[(M, n)] = np.array(sols, dtype=np.int64).reshape(-1, J.phi(M))
    return _FULL[(M, n)]


_FC = {}


def exact_fibre_supp(u, Mx, r, nU):
    """As spec4.fibre_supp; the non-prime-power branch decided exactly."""
    key = (u, Mx, r)
    if key in _FC:
        return _FC[key]
    pf = J.prime_factors(u)
    if u == 1 or len(pf) == 1:
        res = ORIG_FIBRE_SUPP(u, Mx, r, nU)  # integer arithmetic in spec4
    elif not any(r):
        res = 0
    elif XL.abs2_vs(u, list(r), nU * nU) > 0:
        res = -1
    else:
        m = 1
        while XL.abs2_vs(u, list(r), m * m) > 0:
            m += 1
        res = m
    _FC[key] = res
    return res


def exact_ok(row, u, X, n, mu):
    """X X^(-1) = n + mu V exactly."""
    nV, d = X.shape
    uu = max(u, 1)
    A = np.zeros((nV, uu), dtype=np.int64)
    A[:, :d] = X
    B = A[:, (-np.arange(uu)) % uu]
    shift = (np.arange(uu)[None, :] - np.arange(uu)[:, None]) % uu
    R = np.einsum("dhj,hjm->dm", A[row.addV], B[:, shift])
    red = R @ J.redmat(uu)
    target = np.zeros((nV, d), dtype=np.int64)
    target[:, 0] = mu
    target[0, 0] += n
    return bool((red == target).all())


ORIG_FIBRE_SUPP = S.fibre_supp
S.norm_solutions = exact_norm
S.full_solutions = exact_full
S.fibre_supp = exact_fibre_supp
S.exact_ok = exact_ok


def channel_list(row, u, deadline):
    """-> (info, number of X with all V-translates); raises XL.Cut when cut."""
    cl = next(c for c in row.classes() if c["u"] == u)
    ok, allX, info = S.channel_list_spec(row, cl, deadline, dict(J.CAPS))
    info = {k: v for k, v in info.items() if k != "spec"} | {"engine": "spec-exact"}
    if not ok:
        raise XL.Cut(f"spectral: {info.get('cut')}")
    return info, int(len(allX))
