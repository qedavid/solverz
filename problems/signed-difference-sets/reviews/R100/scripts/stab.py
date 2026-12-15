"""Stabiliser of an SDS in AGL(2,p) x {+-1} for C_p x C_p objects."""
import sys, itertools
from sds import load, elems, add
o, p = sys.argv[1], int(sys.argv[2])
mods, D = load(o); G = elems(mods)
cnt = 0; lin = []
for m in itertools.product(range(p), repeat=4):
    a, b, c, d = m
    if (a*d - b*c) % p == 0: continue
    img = {((a*x + b*y) % p, (c*x + d*y) % p): s for (x, y), s in D.items()}
    for t in G:
        for sg in (1, -1):
            if all(D.get(add(x, t, mods), 0) == s*sg for x, s in img.items()):
                cnt += 1; lin.append((m, t, sg))
print(o, "stabiliser order in AGL(2,%d) x sign:" % p, cnt)
for r in lin[:12]: print(r)
