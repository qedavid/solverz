"""Independent DP for rigidity: no c on orbits (|c| <= m-1) with sum l c = m and sum l c^2 = m^2."""
import math
def only_monomial(sizes, m):
    states = {(0, 0)}
    for l in sizes:
        top = min(m - 1, math.isqrt(m * m // l))
        new = set(states)
        for (a, en) in states:
            for c in range(-top, top + 1):
                if c == 0: continue
                e2 = en + l * c * c
                if e2 <= m * m: new.add((a + l * c, e2))
        states = new
    return (m, m * m) not in states
