"""Example 9.4 (ex:twins): the four (243,121,40) sets O525..O528, their pieces, coset sums, characters."""
import itertools
import numpy as np
from common import sds_params, load_object

def report(name, sub_axis_split):
    """sub_axis_split: the last axis has modulus 3*m; N = the subgroup where the last coordinate is 0 mod 3
    (for O526 the first axis is the Z_3 and N = {0} x rest)."""
    mods, params, D = load_object(name)
    print(f"== {name} {mods} header {params} computed {sds_params(D)}")
    return mods, D

def pieces_last(D):
    """Pieces A_t(a.., b) = D(a.., 3b+t) on N = <everything, 3 * last>."""
    return [D[..., t::3] for t in range(3)]

def char_abs(A):
    return np.abs(np.fft.fftn(A))

def check_pieces(As, label):
    sums = [int(A.sum()) for A in As]
    weights = [int(np.count_nonzero(A)) for A in As]
    F = [char_abs(A) for A in As]
    zero = (0,) * As[0].ndim
    ok_exactly_one, vals, owners = True, set(), [0, 0, 0]
    for idx in itertools.product(*[range(m) for m in As[0].shape]):
        if idx == zero:
            continue
        nz = [t for t in range(3) if F[t][idx] > 1e-6]
        if len(nz) != 1:
            ok_exactly_one = False
        else:
            owners[nz[0]] += 1
        for t in nz:
            vals.add(round(float(F[t][idx]), 6))
    print(f"   {label}: N-shape {As[0].shape}, coefficient sums {sums}, weights {weights}, "
          f"every nontrivial character nonzero on exactly one piece: {ok_exactly_one}, nonzero absolute values {sorted(vals)}, "
          f"characters per piece {owners}")
    return F

# O527: Z9 x Z27, D(a, 3b+t) = A_t(a,b)
m527, D527 = report("O527", None)
A527 = pieces_last(D527)
check_pieces(A527, "O527 pieces")
# O526: Z3 x Z9 x Z9, D(t,a,b) = A_t(a,b)
m526, D526 = report("O526", None)
A526 = [D526[t] for t in range(3)]
check_pieces(A526, "O526 pieces")
print("   same pieces A_0, A_1, A_2 in O526 and O527:", all((A526[t] == A527[t]).all() for t in range(3)))
# O528: Z3 x Z3 x Z27, pieces on Z3 x Z3 x Z9
m528, D528 = report("O528", None)
check_pieces(pieces_last(D528), "O528 pieces")
# O525: Z3^3 x Z9, pieces on Z3^4
m525, D525 = report("O525", None)
A525 = pieces_last(D525)
F = check_pieces(A525, "O525 pieces")
# ovoids: the projective points (characters up to sign) owned by each piece; an ovoid of PG(3,3) is a
# 10-cap (no three collinear).
def proj_points(Fm):
    pts = set()
    for idx in itertools.product(range(3), repeat=4):
        if idx != (0, 0, 0, 0) and Fm[idx] > 1e-6:
            neg = tuple((-x) % 3 for x in idx)
            pts.add(min(idx, neg))
    return pts
def is_cap(pts):
    pts = list(pts)
    S = set(pts)
    for p, q in itertools.combinations(pts, 2):
        for c in (1, 2):
            r = tuple((x + c * y) % 3 for x, y in zip(p, q))
            r = min(r, tuple((-x) % 3 for x in r))
            if r in S:
                return False
    return True
import itertools as it
for t in range(3):
    P = proj_points(F[t])
    print(f"   piece {t}: {len(P)} points of PG(3,3); a cap: {is_cap(P)}")
    if len(P) == 20:
        # can it be split into two 10-caps (ovoids)?
        P = sorted(P); found = 0
        for half in it.combinations(P[1:], 9):
            h1 = set(half) | {P[0]}
            if is_cap(h1) and is_cap(set(P) - h1):
                found += 1
        print(f"      splits into two disjoint 10-caps in {found} ways")
# the flat transfer by hand: move the pieces of O527 into Z3 x Z9 x Z9 (that is O526 by the equality above);
# and into Z3^2 x Z27? no subgroup Z9^2 there. Groups of order 243 with a subgroup Z9 x Z9: partitions of 5
# with at least two parts >= 2.
parts = [p for p in [(5,), (4, 1), (3, 2), (3, 1, 1), (2, 2, 1), (2, 1, 1, 1), (1, 1, 1, 1, 1)]]
print("abelian groups of order 243:", len(parts), "; with a subgroup Z9^2:", [p for p in parts if sum(1 for x in p if x >= 2) >= 2])
