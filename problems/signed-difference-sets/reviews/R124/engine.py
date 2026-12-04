"""Refuter independent engine for the E-pattern criterion (no code shared with scratch/epattern).
H = Z_{p^j} x K as a numpy array; P = <(r,0)>, r = p^(j-1); Hbar = Z_r x K.
E1 is tested in Fourier form (|psi(E)|^2 = nprime for every character psi nontrivial on P), then re-checked exactly
from the definition.  No support filter (S2) is used.  Pairs (zeta, E) are rebuilt as Y and checked against
C3 on H exactly, box and (M)."""
import itertools, math, sys
import numpy as np


class Grp:
    def __init__(self, shape):
        self.shape = tuple(shape)
        self.N = int(np.prod(self.shape)) if self.shape else 1
        self.elems = list(itertools.product(*[range(m) for m in self.shape]))
        self.idx = {e: i for i, e in enumerate(self.elems)}
        if self.shape:
            co = np.array(self.elems, dtype=np.int64).reshape(self.N, len(self.shape))
            sm = (co[:, None, :] + co[None, :, :]) % np.array(self.shape)
            self.add = np.ravel_multi_index(tuple(sm[:, :, i] for i in range(len(self.shape))), self.shape).astype(np.int64)
        else:
            self.add = np.zeros((1, 1), dtype=np.int64)

    def corr(self, F):
        """C_F(g) = sum_h F(h) F(h+g), exact integers."""
        F = np.asarray(F, dtype=np.int64)
        return np.array([int(np.dot(F, F[self.add[:, g]])) for g in range(self.N)], dtype=np.int64)


def setup(v, k, lam, p, j, kshape, b):
    q = p ** j
    r = q // p
    Kn = int(np.prod(kshape)) if kshape else 1
    assert v % (q * Kn) == 0
    c = v // (q * Kn)
    n = k - lam
    assert n % p ** (2 * b) == 0
    s2 = k + lam * (v - 1)
    s = math.isqrt(s2)
    assert s * s == s2
    return dict(v=v, k=k, lam=lam, p=p, j=j, kshape=tuple(kshape), b=b, q=q, r=r, c=c, n=n,
                np_=n // p ** (2 * b), m=(2 * c) // p ** b, s=s,
                H=Grp((q,) + tuple(kshape)), Hb=Grp((r,) + tuple(kshape)))


def coset_index(P):
    """hidx[hb][t] = flat index in H of (xbar + t r, kappa)."""
    H, Hb, r, p = P["H"], P["Hb"], P["r"], P["p"]
    out = np.zeros((Hb.N, p), dtype=np.int64)
    for i, e in enumerate(Hb.elems):
        for t in range(p):
            out[i, t] = H.idx[(e[0] + t * r,) + e[1:]]
    return out


def vectors(p, m, budget):
    out = []
    for e in itertools.product(range(m + 1), repeat=p):
        if min(e) == 0 and max(e) > 0:
            w = p * sum(x * x for x in e) - sum(e) ** 2
            if w <= budget:
                out.append((e, w))
    return out


def e_solutions(P, translate=True, limit=None):
    """All E: H -> [0,m], min 0 per coset, sum of w = (p-1) nprime, with E1; support contains 0 if translate."""
    p, Hb, H = P["p"], P["Hb"], P["H"]
    B = (p - 1) * P["np_"]
    vecs = vectors(p, P["m"], B)
    if not vecs:
        return []
    byw = {}
    for e, w in vecs:
        byw.setdefault(w, []).append(e)
    ws = sorted(byw)
    hidx = coset_index(P)
    shapeH = H.shape
    q = P["q"]
    mask = np.zeros(shapeH, dtype=bool)
    for f in range(q):
        if f % p:
            mask[f] = True
    target = P["np_"]
    sols = []

    def comps(rem, i0, acc):
        if rem == 0:
            yield tuple(acc)
            return
        for i in range(i0, len(ws)):
            if ws[i] <= rem:
                yield from comps(rem - ws[i], i, acc + [ws[i]])

    for ms in comps(B, 0, []):
        t = len(ms)
        if t > Hb.N:
            continue
        orders = set(itertools.permutations(ms))
        rests = itertools.combinations(range(1, Hb.N), t - 1) if translate else itertools.combinations(range(Hb.N), t)
        for rest in rests:
            S = ((0,) + rest) if translate else rest
            for wo in orders:
                combos = np.array(list(itertools.product(*[byw[w] for w in wo])), dtype=np.int64)
                arr = np.zeros((len(combos), H.N), dtype=np.int64)
                for col, hb in enumerate(S):
                    arr[:, hidx[hb]] = combos[:, col, :]
                F = np.fft.fftn(arr.reshape((len(combos),) + shapeH), axes=tuple(range(1, len(shapeH) + 1)))
                A2 = (F.real ** 2 + F.imag ** 2)[:, mask]
                ok = np.all(np.abs(A2 - target) < 1e-6, axis=1)
                for i in np.nonzero(ok)[0]:
                    sols.append(arr[i].copy())
                    if limit and len(sols) >= limit:
                        return sols
    return sols


def e1_exact(P, E):
    H, p, r = P["H"], P["p"], P["r"]
    C = H.corr(E)
    u = H.idx[(r,) + tuple(0 for _ in P["kshape"])]
    for g in range(H.N):
        gd = g
        for d in range(1, p):
            gd = H.add[gd, u]
            if C[g] - C[gd] != P["np_"] * (int(g == 0) - int(gd == 0)):
                return False
    return True


def roots(P, cap=None):
    """All zeta on Hbar: |zeta| <= c, p sum = s, p^2 sum sq = n + lam p c, p^2 C(g) = lam p c (g != 0)."""
    p, c, s, n, lam, Hb = P["p"], P["c"], P["s"], P["n"], P["lam"], P["Hb"]
    if s % p or (n + lam * p * c) % (p * p) or (lam * p * c) % (p * p):
        return [], 0
    S0, Q0, L0 = s // p, (n + lam * p * c) // (p * p), (lam * p * c) // (p * p)
    N = Hb.N
    out = []
    z = [0] * N
    cnt = [0]

    def feas(rem, R, Q):
        if rem == 0:
            return R == 0 and Q == 0
        return abs(R) <= rem * c and 0 <= Q <= rem * c * c and R * R <= rem * Q and (Q - R) % 2 == 0

    def go(i, R, Q):
        cnt[0] += 1
        if cap and cnt[0] > cap:
            raise RuntimeError("cap")
        if i == N:
            C = Hb.corr(z)
            if C[0] == Q0 and all(C[g] == L0 for g in range(1, N)):
                out.append(list(z))
            return
        for x in range(-c, c + 1):
            if feas(N - i - 1, R - x, Q - x * x):
                z[i] = x
                go(i + 1, R - x, Q - x * x)
        z[i] = 0

    if feas(N, S0, Q0):
        go(0, S0, Q0)
    return out, cnt[0]


def mbar(y, c):
    return c if (y - c) % 2 == 0 else c - 1


def m_ok(P, Y):
    k, c = P["k"], P["c"]
    A = int(np.abs(Y).sum())
    return A <= k and (k - A) % 2 == 0 and k <= sum(mbar(int(y), c) for y in Y)


def c3_ok(P, Y):
    H, c, lam, n, s = P["H"], P["c"], P["lam"], P["n"], P["s"]
    if int(Y.sum()) != s or np.any(np.abs(Y) > c):
        return False
    C = H.corr(Y)
    return C[0] == lam * c + n and bool(np.all(C[1:] == lam * c))


def pair(P, Es, Z):
    p, b, c, Hb = P["p"], P["b"], P["c"], P["Hb"]
    hidx = coset_index(P)
    Z = np.array(Z, dtype=np.int64)
    st = dict(pairs=0, boxok=0, mok=0, found=0, c3fail=0)
    found = []
    for E in Es:
        Ec = E[hidx]
        sig = Ec.sum(axis=1)
        mx = Ec.max(axis=1)
        A = Z - p ** (b - 1) * sig[None, :]
        okb = np.all(A >= -c, axis=1) & np.all(A + p ** b * mx[None, :] <= c, axis=1)
        st["pairs"] += len(Z)
        for zi in np.nonzero(okb)[0]:
            st["boxok"] += 1
            Y = np.zeros(P["H"].N, dtype=np.int64)
            for hb in range(Hb.N):
                Y[hidx[hb]] = A[zi, hb] + p ** b * Ec[hb]
            if not m_ok(P, Y):
                continue
            st["mok"] += 1
            if c3_ok(P, Y):
                st["found"] += 1
                found.append(Y)
            else:
                st["c3fail"] += 1
    return st, found


def decide(v, k, lam, p, j, kshape, b, root_cap=None, translate=True):
    P = setup(v, k, lam, p, j, kshape, b)
    Es = e_solutions(P, translate=translate)
    info = dict(c=P["c"], np_=P["np_"], m=P["m"], s=P["s"], esols=len(Es),
                e1_exact_fail=sum(1 for E in Es if not e1_exact(P, E)))
    if not Es:
        info["verdict"] = "KILL-E"
        return info, P, Es, None, []
    Z, nodes = roots(P, cap=root_cap)
    info.update(roots=len(Z), rootnodes=nodes)
    if not Z:
        info["verdict"] = "KILL-ROOT"
        return info, P, Es, Z, []
    st, found = pair(P, Es, Z)
    info.update(st)
    info["verdict"] = "FOUND" if found else "KILL"
    return info, P, Es, Z, found
