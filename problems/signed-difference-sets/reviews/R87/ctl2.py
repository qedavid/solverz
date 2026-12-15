"""Controls for angle2.py: (1) the order-4 list on Z5 (m = 3) against brute force over all Gaussian vectors with
Y Y* = 9 delta (no multiplier); (2) O130, O215: for every surjection U -> Z4 x Z2, the object's six channels lie in
angle2's lists (after centring Y00) and the E1-E4 identities hold (z, w, A, B integral, reconstruction, parity, Parseval)."""
import sys, math, itertools, collections, re
import numpy as np
from angle2 import gauss_list
from angle1 import L0_list, L1_list, orbits
WT = sys.argv[1]
# (1)
q, m = 5, 3
out = set()
def rec(i, cur, rem):
    if i == 2 * q:
        if rem: return
        A = np.array(cur[:q]); B = np.array(cur[q:])
        for g in range(1, q):
            A2, B2 = np.roll(A, -g), np.roll(B, -g)
            if int((A * A2 + B * B2).sum()) or int((B * A2 - A * B2).sum()): return
        out.add(tuple(cur)); return
    r = math.isqrt(rem)
    for a in range(-r, r + 1): rec(i + 1, cur + [a], rem - a * a)
rec(0, [], m * m)
Tg, orbs, base, T4 = gauss_list(q, 3, m, 4)
mine = {tuple(A) + tuple(B) for A, B in T4}
print('order-4 list on Z5, m=3: multiplier form', len(mine), 'brute force', len(out), 'equal:', mine == out)
# (2)
HDR = re.compile(r"^(C\d+(?:xC\d+)*)\s*\((\d+),(\d+),(-?\d+)\)")
def load(oid):
    L = [l.split() for l in open(WT + "/objects/" + oid + ".txt") if l.strip()]
    mt = HDR.match(" ".join(L[0])); mods = [int(x[1:]) for x in mt[1].split("x")]
    return mods, (int(mt[2]), int(mt[3]), int(mt[4])), {tuple(int(x) % mods[i] for i, x in enumerate(t[:-1])): (1 if t[-1] == "+" else -1) for t in L[1:]}
for oid in ("O130", "O215"):
    mods, (v, k, lam), D = load(oid); n = k - lam; m = math.isqrt(n // 4); qq = 5
    two = [x & -x for x in mods]; nU = math.prod(two); s = math.isqrt(n + lam * v)
    if sum(e for e in D.values()) < 0: D = {g: -e for g, e in D.items()}
    L0 = L0_list(qq, 3, m, s // 2, lam * nU // 4, nU // 2)
    _, T = L1_list(qq, 3, m); Ts = {tuple(Y) for Y in T} | {tuple(-Y) for Y in T}
    T4s = {tuple(A) + tuple(B) for A, B in gauss_list(qq, 3, m, nU // 4)[3]}
    # surjections U -> Z4 x Z2: phi(u) = (a.u mod 4, b.u mod 2), u = 2-parts of coordinates
    Ugr = [t for t in two]
    cnt = collections.Counter()
    for a in itertools.product(*[range(4) for _ in Ugr]):
        for b in itertools.product(*[range(2) for _ in Ugr]):
            # well-defined: a_i * (t_i) = 0 mod 4 and b_i t_i = 0 mod 2 when composing with u mod t_i
            if any((ai * ti) % 4 for ai, ti in zip(a, Ugr)) or any((bi * ti) % 2 for bi, ti in zip(b, Ugr)): continue
            img = {((sum(ai * u for ai, u in zip(a, us)) % 4), (sum(bi * u for bi, u in zip(b, us)) % 2)) for us in itertools.product(*[range(t) for t in Ugr])}
            if len(img) != 8: continue
            W = np.zeros((4, 2, qq), dtype=np.int64)
            for g, e in D.items():
                us = [g[i] % Ugr[i] for i in range(len(g))]; x = sum(g[i] * (v // nU // 1) for i in range(0)) 
                xv = 0
                for i, gi in enumerate(g):
                    o = mods[i] // Ugr[i]
                    if o > 1: xv = gi % o
                W[sum(ai * u for ai, u in zip(a, us)) % 4, sum(bi * u for bi, u in zip(b, us)) % 2, xv] += e
            ch = {}
            for ta in range(4):
                for tb in range(2):
                    X = sum((1j ** (ta * i)) * ((-1) ** (tb * j)) * W[i, j] for i in range(4) for j in range(2))
                    ch[(ta, tb)] = X / 2
            Y00 = np.real(ch[(0, 0)]).round().astype(np.int64)
            cen = [c0 for c0 in range(qq) if any((np.roll(Y00, -c0) == Y).all() for Y in L0)]
            ok = bool(cen)
            if ok:
                c0 = cen[0]
                for key in ((2, 0), (0, 1), (2, 1)):
                    Y = np.real(ch[key]); ok &= np.allclose(Y, Y.round()) and tuple(np.roll(Y.round().astype(np.int64), -c0)) in Ts
                for key in ((1, 0), (1, 1)):
                    Y = ch[key]; A = np.roll(np.real(Y).round().astype(np.int64), -c0); B = np.roll(np.imag(Y).round().astype(np.int64), -c0)
                    ok &= (tuple(A) + tuple(B) in T4s) or (tuple(A) + tuple(-B) in T4s)
            # E1-E4 directly
            z = [(W[ib] + W[ib + 2]).sum(0) for ib in (0, 1)]
            zz = [W[ib, 0] + W[ib + 2, 0] + W[ib, 1] + W[ib + 2, 1] for ib in (0, 1)]
            w_ = [W[ib, 0] + W[ib + 2, 0] - W[ib, 1] - W[ib + 2, 1] for ib in (0, 1)]
            A_ = [W[ib, 0] - W[ib + 2, 0] + W[ib, 1] - W[ib + 2, 1] for ib in (0, 1)]
            B_ = [W[ib, 0] - W[ib + 2, 0] - W[ib, 1] + W[ib + 2, 1] for ib in (0, 1)]
            integral = all((x % 2 == 0).all() for x in zz + w_ + A_ + B_)
            c = nU // 8
            pars = all(((zz[ib] // 2 + w_[ib] // 2 + A_[ib] // 2 + B_[ib] // 2) % 2 == 0).all() for ib in (0, 1))
            parse = all(((zz[ib] // 2) ** 2 + (w_[ib] // 2) ** 2 + (A_[ib] // 2) ** 2 + (B_[ib] // 2) ** 2 <= 4 * c * c).all() for ib in (0, 1))
            cnt[(ok, integral, pars, parse)] += 1
    print(oid, mods, (v, k, lam), 'surjections U->Z4xZ2: (channels in lists, E1 integral, E3 parity, E4 Parseval) ->', dict(cnt))
