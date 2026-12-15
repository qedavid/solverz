"""Teeth of the controls: (a) a set with one sign flipped is refused by is_sds; (b) on quotients where n is square and
prime to |H| but some prime of n is NOT self-conjugate mod exp H, how often is the image still rigid (the test must be
able to fail)."""
import glob, os, math, itertools
import mine, gen
from ctl_known import load, is_sds, to_coords
flip_ok = 0; flip_n = 0; tot = 0; rigid = 0; ex = None
for p in sorted(glob.glob(mine.WT + "/objects/O*.txt")):
    fac, v, k, lam, D = load(p)
    if v > 400: continue
    n = k - lam
    x0 = next(iter(D)); D2 = dict(D); D2[x0] = -D2[x0]
    flip_n += 1; flip_ok += (not is_sds(fac, k, lam, D2))
    q = mine.isqrt_exact(n)
    if q is None or q < 2: continue
    C, tc = to_coords(fac); Dc = {tc(x): d for x, d in D.items()}
    for nu in itertools.product(*[range(e + 1) for (_, e) in C]):
        idh, mh = gen.build(C, nu); N = math.prod(mh)
        if N == 1 or math.gcd(N, n) != 1 or gen.rigid_ok(mh, n): continue
        Y = {}
        for x, d in Dc.items():
            h = tuple(x[i] % (C[i][0] ** nu[i]) for i in idh); Y[h] = Y.get(h, 0) + d
        vals = sorted(Y.get(h, 0) for h in gen.elems(mh))
        tot += 1
        r = len(set(vals)) <= 2 and (vals.count(vals[0]) == 1 or vals.count(vals[-1]) == 1) and (vals[-1] - vals[0]) in (0, q)
        rigid += r
        if not r and ex is None: ex = (os.path.basename(p), fac, (v, k, lam), mh, vals[:8])
print("flipped sets refused", flip_ok, "/", flip_n)
print("non-self-conjugate quotients", tot, "rigid images among them", rigid, "example non-rigid", ex)
