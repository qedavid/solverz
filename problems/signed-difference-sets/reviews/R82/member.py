"""Are a stored set's Delta and its line channels Y_L members of red4's lists (Delta up to the C10 translate, Y_L as placements)?"""
import math
from zp import *
from t1check import load, chans
from join4 import factor
import red4
for oid, r in (('O25', 7), ('O23', 5)):
    fac, (v, k, lam), D = load(oid); p = 3; n = k - lam; n1 = n // 9; s = math.isqrt(n + lam * v)
    Vf, dirs, X, X0 = chans(fac, D, p)
    X0l = [X0.get((0, x), 0) for x in range(r)]
    if sum(X0l) < 0: D = {g: -c for g, c in D.items()}; Vf, dirs, X, X0 = chans(fac, D, p); X0l = [X0.get((0, x), 0) for x in range(r)]
    M = set(u for u in range(1, r) if math.gcd(u, r) == 1)
    for q in factor(n1): M &= powers(q % r, r)
    Ds = red4.deltas(r, n1, lam, s // 3, M)
    hs = [h for h in range(r) if [X0l[(x + h) % r] // 3 for x in range(r)] in Ds]
    T = tgroup(p, r, factor(n1)); found, _, _ = channels(p, r, n1, T, 1)
    plc = {tuple(Y.get((x - c) % r, (0, 0, 0)) for x in range(r)) for _, Y in found for c in range(r)}
    h = hs[0] if hs else 0
    inl = []
    for L in dirs:
        Yl = tuple(canon(tuple(t // 3 for t in [a - X[L].get((0, x), [0]*3)[2] for a in X[L].get((0, x), [0]*3)])) for x in [(xx + h) % r for xx in range(r)])
        inl.append(Yl in plc)
    print(oid, 'Delta translates in list:', hs, 'channels in placement list:', inl)
