"""Controls on stored sets: H1-H3 (halved twisted contractions) and H4 (centres of all channels) for every (rho, kappa)."""
import sys, itertools, math, cmath, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from obj import load, autocorr
def chars(Uf):
    return list(itertools.product(*[range(t) for t in Uf]))
def corder(a, Uf):
    return max([t // math.gcd(ai, t) for ai, t in zip(a, Uf)] + [1])
def run(name, p, m):
    o = load(name); D = o['D']; Uf, Vf = o['Uf'], o['Vf']; lam = o['lam']
    n = o['k'] - lam; assert n == 4 * m * m
    ac = autocorr(D); z = np.zeros_like(ac); z.flat[0] = n; assert np.all(ac == z + lam), 'not SDS'
    rU = len(Uf); Us = list(itertools.product(*[range(t) for t in Uf])); oU = len(Us)
    Vs = list(itertools.product(*[range(f) for f in Vf])); q = len(Vs)
    Dm = D.reshape(oU, q)
    bad = 0; tested = 0
    for rho_c in chars(Uf):
        A = corder(rho_c, Uf)
        if A < 2: continue
        a = A.bit_length() - 1
        rho = [sum(ai * ui * (A // t) if (A % t == 0) else (ai * ui * A // t) for ai, ui, t in zip(rho_c, u, Uf)) % A for u in Us]
        for kap_c in chars(Uf):
            if corder(kap_c, Uf) > 2: continue
            kap = [(-1) ** (sum(ki * ui * 2 // t for ki, ui, t in zip(kap_c, u, Uf)) % 2) for u in Us]
            W = np.zeros((A, q), dtype=np.int64)
            for j, u in enumerate(Us): W[rho[j]] += kap[j] * Dm[j]
            h = A // 2; tested += 1
            if np.any((W - np.roll(W, -h, axis=0)) % 2): bad += 1; print('H1 fails', rho_c, kap_c); continue
            Z = (W[:h] + W[h:]) // 2 if h >= 1 else W
            if h == 0: continue
            Zs = Z.reshape([h] + Vf)
            box = oU // A
            if np.abs(Z).max() > box: bad += 1; print('box fails', rho_c, kap_c)
            # expected autocorrelation: (1/4) contraction of kappa(n + lam G)
            KG = np.zeros((h, q), dtype=np.int64)
            for j, u in enumerate(Us): KG[rho[j] % h] += kap[j]
            exp = np.zeros((h, q), dtype=np.int64); exp[0, 0] = n
            exp = exp + lam * KG  # KG constant in x
            exp4 = exp // 4
            if np.any(exp % 4) or np.any(autocorr(Zs).reshape(h, q) != exp4): bad += 1; print('autocorr fails', rho_c, kap_c)
            # orbit-constancy about a centre c in Q: Z(p(y - c) + c) = Z(y)
            cs = []
            for ci in range(h):
                for cv in Vs:
                    ok = True
                    for i in range(h):
                        for xv in Vs:
                            yi = (p * (i - ci) + ci) % h
                            yv = tuple((p * (xa - c) + c) % f for xa, c, f in zip(xv, cv, Vf))
                            if Zs[(yi,) + yv] != Zs[(i,) + xv]: ok = False; break
                        if not ok: break
                    if ok: cs.append((ci, cv))
            if not cs: bad += 1; print('no centre', rho_c, kap_c)
    print(name, 'H1-H3 pairs (rho, kappa) tested', tested, 'failures', bad)
    # H4: centre of every channel in V, Galois-twisted: X_tau(p(x-c)+c) = eta X_{tau^p}(x)
    def chan(a):
        ph = np.array([cmath.exp(2j * math.pi * sum(ai * ui / t for ai, ui, t in zip(a, u, Uf))) for u in Us])
        return ph @ Dm
    X = {a: chan(a) for a in chars(Uf)}
    cent = {}
    for a in chars(Uf):
        ap = tuple((p * ai) % t for ai, t in zip(a, Uf)); cs = []
        for cv in Vs:
            perm = [Vs.index(tuple((p * (xa - c) + c) % f for xa, c, f in zip(xv, cv, Vf))) for xv in Vs]
            L = X[a][perm]; Rr = X[ap]
            j = int(np.argmax(np.abs(Rr))); eta = L[j] / Rr[j]
            if abs(abs(eta) - 1) < 1e-6 and np.allclose(L, eta * Rr, atol=1e-6): cs.append(cv)
        cent[a] = cs
    nocent = [a for a in cent if not cent[a]]
    viol = 0; pairs = 0
    for a in chars(Uf):
        for s in chars(Uf):
            s2 = tuple((2 * si) % t for si, t in zip(s, Uf))
            b = tuple((ai + si) % t for ai, si, t in zip(a, s2, Uf))
            pairs += 1
            if set(cent[a]) != set(cent[b]): viol += 1
    print(name, 'channels without centre', len(nocent), '; pairs (tau, tau*rho^2) with different centre sets', viol, 'of', pairs,
          '; distinct centres', sorted(set(c for a in cent for c in cent[a])))
if __name__ == '__main__':
    run('O130', 3, 3); run('O215', 3, 3)
