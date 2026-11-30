"""Steps 3-5, own enumeration (exact ints; no code from scratch/twins).

A line carries a set S of class labels (distinct a in Z7), each with a datum (u, r): u one of the six
units, r in Z7.  F(x, m) = sum_c T_{u_c}(r_c - a_c x - m).  D on the line is (sigma(x) + F(x, m)) / 7.
 feasible  : for every x some sigma(x) in [-7, 7] has sigma(x) + F(x, m) in {0, ±7} for all m
 relaxed   : the same with sigma(x) any integer
No shear reduction: every label set of the given size is enumerated.
"""
import itertools, sys
import numpy as np
import cyc

OK = np.array([-7, 0, 7])


def grids(units):
    """per label a: array [datum, x, m] and the datum names."""
    names = [(nm, r) for nm in units for r in range(7)]
    pats = {nm: np.array(cyc.T(u), dtype=np.int64) for nm, u in units.items()}
    x = np.arange(7)[:, None]
    m = np.arange(7)[None, :]
    G = {a: np.stack([pats[nm][(r - a * x - m) % 7] for nm, r in names]) for a in range(7)}
    return names, G


def row_sigma_sets(F):
    """F: [..., 7(x), 7(m)] -> bool [..., 7(x), 15]: sigma in [-7, 7] feasible for the row (brute force)."""
    sig = np.arange(-7, 8, dtype=np.int16)
    out = np.zeros(F.shape[:-1] + (15,), dtype=bool)
    for i, sg in enumerate(sig):
        V = F + sg
        out[..., i] = ((V == -7) | (V == 0) | (V == 7)).all(axis=-1)
    return out, sig


def rows_relaxed(F):
    """bool [..., 7(x)]: some integer sigma (unbounded) puts the row into {0, ±7}:
    all values congruent mod 7 and max - min <= 14."""
    r = F % 7
    return (r == r[..., :1]).all(axis=-1) & (F.max(axis=-1) - F.min(axis=-1) <= 14)


def run(units, q, label="", sq=168, verbose=True):
    names, G = grids(units)
    nd = len(names)
    tot = feas = relaxed = 0
    par_bad = 0
    best_rows = 0
    sig_seen = set()
    sets = list(itertools.combinations(range(7), q))
    for S in sets:
        F = np.zeros((1,) * q + (7, 7), dtype=np.int16)
        for i, a in enumerate(S):
            shape = [1] * q + [7, 7]
            shape[i] = nd
            F = F + G[a].astype(np.int16).reshape(shape)
        # step 3 identities: sum_m F = 0 on every row; sum_{x,m} F^2 = 7 * sq * q
        F64 = F.astype(np.int64)
        par_bad += int((F64.sum(axis=-1) != 0).sum()) + int(((F64 * F64).sum(axis=(-1, -2)) != 7 * sq * q).sum())
        del F64
        R, sig = row_sigma_sets(F)                 # [d1..dq, x, sig]
        rows_ok = R.any(axis=-1)                   # [d1..dq, x]
        ok = rows_ok.all(axis=-1)
        okr = rows_relaxed(F).all(axis=-1)
        assert not (ok & ~okr).any()
        tot += ok.size
        feas += int(ok.sum())
        relaxed += int(okr.sum())
        best_rows = max(best_rows, int(rows_ok.sum(axis=-1).max()))
        sig_seen |= {int(sig[i]) for i in range(15) if R[..., i].any()}
    if verbose:
        print(f"{label} q = {q}: label sets {len(sets)}, "
              f"data per set {nd ** q}, cases {tot}, feasible {feas}, feasible with unbounded sigma {relaxed}, "
              f"most rows x feasible in one case {best_rows}/7, row-feasible sigma values {sorted(sig_seen)}, "
              f"step-3 identity violations {par_bad}", flush=True)
    return feas


def q1_detail(units):
    names, G = grids(units)
    out = {}
    for a in range(7):
        R, sig = row_sigma_sets(G[a].astype(np.int16))
        for d, (nm, r) in enumerate(names):
            sets = [tuple(int(v) for v in sig[R[d, x]]) for x in range(7)]
            out.setdefault(nm, set()).add(tuple(sets))
    for nm, v in out.items():
        print(f"   q = 1, u = {nm}: sigma sets per row over all labels and shifts: {v}")


if __name__ == "__main__":
    print("patterns mod 7:", {nm: sorted({t % 7 for t in cyc.T(u)}) for nm, u in cyc.UNITS196.items()})
    run(cyc.UNITS196, 1, "n=196")
    q1_detail(cyc.UNITS196)
    run(cyc.UNITS196, 2, "n=196")
    run(cyc.UNITS196, 3, "n=196")
    print("positive control, n = 98 units (sets O500, O501 exist; their lines carry 0, 1 or 2 classes):")
    for q in (1, 2, 3):
        run(cyc.UNITS98, q, "n=98", sq=84)
