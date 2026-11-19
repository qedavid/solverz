"""Negative control for MF + norm test (no coefficient bound, pos off) on H = Z217 = Z7 x Z31:
D = T7 (x) U31 with T7 = -1 + Q (T T^-1 = 4 on Z7) and U31 a nontrivial U U^-1 = 25 on Z31 fixed by <5> mod 31.
D D^-1 = 100 (n = 100, lam = 0).  5 is not a multiplier (5 is a non-square mod 7).  Every t that my code or F2's qscan2
claims must fix the normalised D.  Also: D' = T7 (x) 5[0] and D'' = 2[0] (x) U31."""
import sys, math, itertools
import numpy as np
from mfi import Grp, enum_T, norm_identity_fails, cyc, closure, factor
sys.path.insert(0, "problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/F2-cutsearch")
import qscan2
G31 = Grp([31]); L, c = enum_T(G31, 5, 5); U = [T for T in L if len(T) > 1][0]
print('U31 options', len(L), 'chosen U', sorted(U.items()))
H = Grp([217]); ex = 217
def crt(a7, a31): return (a7 * 31 * pow(31, -1, 7) + a31 * 7 * pow(7, -1, 31)) % 217
T7 = {0: -1, 1: 1, 2: 1, 4: 1}
def tensor(A7, A31):
    D = np.zeros(217, dtype=np.int64)
    for x, a in A7.items():
        for y, b in A31.items(): D[crt(x, y)] += a * b
    return D
def mine(n, fH):   # MF with pos off and no coefficient bound
    G = Grp(fH); F = factor(n); pr = sorted(F); M0 = None
    for p in pr:
        cc = cyc(p, G.ex); M0 = cc if M0 is None else M0 & cc
    cur = set(M0)
    for r in range(1, len(pr)):
        for P in itertools.combinations(pr, r):
            MP = None
            for p in P:
                cc = cyc(p, G.ex); MP = cc if MP is None else MP & cc
            if MP <= cur: continue
            n1 = math.prod(p ** F[p] for p in P); m = n // n1
            msc = math.prod(p ** F[p] for p in pr if p not in P and (G.ex - 1) in cyc(p, G.ex)); mp = m // msc
            if mp == 1: cur = set(closure(list(cur | MP), G.ex)); continue
            if mp * mp > 400: continue
            L, comp = enum_T(G, mp, mp)
            if not comp: continue
            Ln = [T for T in L if T != {0: mp} and all(int(sum(a * G.co[i][j] for i, a in T.items())) % G.f[j] == 0 for j in range(len(G.f)))]
            got = [t for t in MP if t not in cur and all(norm_identity_fails(G, T, t, mp) for T in Ln)]
            cur = set(closure(list(cur) + got, G.ex))
    return M0, cur
def normalise(D):
    s = int(D.sum()); sig = int((np.arange(217) * D).sum()) % 217
    g = (-sig * pow(s % 217, -1, 217)) % 217
    return np.roll(D, g)
for name, D in [('T7xU31', tensor(T7, U)), ('T7x5', tensor(T7, {0: 5})), ('2xU31', tensor({0: 2}, U))]:
    F = np.fft.fft(D); ac = np.rint(np.fft.ifft(F * np.conj(F)).real).astype(np.int64)
    assert ac[0] == 100 and not ac[1:].any()
    Dn = normalise(D); stab = {t for t in range(1, 218) if math.gcd(t, 217) == 1 and (Dn[(np.arange(217) * t) % 217] == Dn).all()}
    M0, Mp = mine(100, [217])
    r = dict(v=217, k=100 + 10**6, lam=10**6, n=100, f=(217,))
    M0b, Mb, notes, opens, _ = qscan2.scan_quotient2(r, (217,))
    print(name, '|stab|', len(stab), '5 in stab', 5 in stab, '| mine |M0|,|M+|', len(M0), len(Mp), 'bad', sorted(set(Mp) - stab)[:5],
          '| F2 |M+|', len(Mb), 'bad', sorted(set(Mb) - stab)[:5], notes)
