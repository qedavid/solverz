# Q2 on the complete lists: every character psi of F has (|psi(z)|^2, |psi(v)|^2) = (x^2, y^2) or (4p, 0); sum z^2 >= x^2.
import sys, itertools, cmath, math; sys.path.insert(0, '.')
from pairX import run
for rk, r, p, x, y in ((2, 7, 37, 6, 4), (3, 7, 37, 6, 4), (3, 7, 109, 18, 4), (3, 7, 151, 24, 2), (3, 11, 157, 23, 3), (3, 11, 181, 25, 3), (2, 11, 31, 5, 3)):
    col = []; run(rk, r, p, None, collect=col)
    kinds = set(); minz = 10 ** 9; bad = 0
    pts = list(itertools.product(range(3), repeat=rk))
    for A, B in col:
        z = {g: 2 * A[g] - B[g] for g in pts}
        minz = min(minz, sum(t * t for t in z.values()))
        for c in pts:
            pz = sum(z[g] * cmath.exp(2j * math.pi * sum(a * b for a, b in zip(c, g)) / 3) for g in pts)
            pv = sum(B[g] * cmath.exp(2j * math.pi * sum(a * b for a, b in zip(c, g)) / 3) for g in pts)
            k = (round(abs(pz) ** 2), round(abs(pv) ** 2)); kinds.add(k)
            if k not in ((x * x, y * y), (4 * p, 0)): bad += 1
    print(f"F=Z_3^{rk} (r,p)=({r},{p}) x={x} y={y}: solutions {len(col)}, kinds seen {sorted(kinds)}, off-kind {bad}, "
          f"min sum z^2 = {minz} (x^2 = {x*x}, 16|F| = {16*3**rk})", flush=True)
