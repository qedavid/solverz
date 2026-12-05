"""He-Chen-Ge Thm 4.1 at m = 1 (stated for m even): build in Z3^3, verify, compare with O7 up to AGL(3,3) and sign.
Then look at O8 (C3 x C9) for the same shape."""
import itertools
from sds import load, is_sds, add, neg, elems
mods = [3, 3, 3]
Dp = {1: 1, 2: -1}             # (3,2,-1) SDS in Z3
D = {}
def put(x, s): D[x] = D.get(x, 0) + s
for y in range(3): put((1, 0, y), 1)          # (x0, 0, G1), x0 = 1
for y in range(3): put((0, y, 0), 1)          # (0, G1, x1), x1 = 0
for a, sa in Dp.items():
    for b, sb in Dp.items(): put((0, a, b), sa * sb)
D = {x: s for x, s in D.items() if s}
print("HCG m=1:", sorted(D.items()), is_sds(mods, D))
# canonical form under AGL(3,3) x sign
G = elems(mods)
mats = [m for m in itertools.product(range(3), repeat=9)]
def det3(m):
    a,b,c,d,e,f,g,h,i = m
    return (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)) % 3
mats = [m for m in mats if det3(m)]
def app(m, x):
    return tuple(sum(m[3*r+c]*x[c] for c in range(3)) % 3 for r in range(3))
def canon(Dx):
    best = None
    for m in mats:
        img = {app(m, x): s for x, s in Dx.items()}
        for t in G:
            for sg in (1, -1):
                key = tuple(sorted((add(x, t, mods), s*sg) for x, s in img.items()))
                if best is None or key < best: best = key
    return best
_, O7 = load("O7")
c1, c2 = canon(D), canon(O7)
print("HCG(m=1) equivalent to O7:", c1 == c2)
