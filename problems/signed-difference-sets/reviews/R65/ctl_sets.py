"""H93 control: on every known set (objects/ + rounds' sets.tsv), check
(1) Theorem G: for t in T (decomposition groups of the primes of n intersected), F = D^(t) D* - lam G has
    |chi(F)| = n for every chi and n D^(t) = F D; channel structure: each psi-part (psi a character of the
    n-primary part G_U) of E_t = F/n is one root of unity of order | 2 ord(psi) times one element of G_V;
(2) inertia statement when G = Z_p x K, p odd, p || v, n = p^a, |K| > 1: some Z_p-translate has
    R(g a, y) = eta R(a, y - z), (p-1) z = 0; eta = -1 & ord z odd => fibre over 0 equals c/p.
Independent code (sdslib.py); numerics checked against rounding."""
import sys, numpy as np, itertools
from math import gcd
from sdslib import *
MAXT = 6
def split_UV(dims, nprimes):
    U = []; V = []
    for m in dims:
        u = 1
        for p in nprimes:
            while m % (u * p) == 0 and (m // u) % p == 0: u *= p
        U.append(u); V.append(m // u)
    return U, V
def channel_test(F, n, dims, nprimes):
    U, V = split_UV(dims, nprimes); r = len(dims)
    E2 = np.zeros(U + V, dtype=np.float64)
    for x in itertools.product(*[range(m) for m in dims]):
        E2[tuple(x[i] % U[i] for i in range(r)) + tuple(x[i] % V[i] for i in range(r))] = F[x] / n
    H = np.fft.fftn(E2, axes=list(range(r))) if r else E2
    bad = 0
    for psi in itertools.product(*[range(u) for u in U]):
        sl = H[psi].reshape(-1); mods = np.abs(sl)
        nz = np.nonzero(mods > 1e-6)[0]
        d = 1
        for i in range(r): d = d * (U[i] // gcd(U[i], psi[i])) // gcd(d, U[i] // gcd(U[i], psi[i]))
        val = sl[nz[0]] if len(nz) == 1 else None
        if len(nz) != 1 or abs(mods[nz[0]] - 1) > 1e-6 or abs(val ** (2 * d) - 1) > 1e-6: bad += 1
    return bad
def inertia_test(D, dims, p, n):
    i0 = [i for i, m in enumerate(dims) if m % p == 0]; assert len(i0) == 1; i0 = i0[0]
    m0 = dims[i0]; Kd = [m if i != i0 else m0 // p for i, m in enumerate(dims)]
    D2 = np.zeros([p] + Kd, dtype=np.int64)
    for x in itertools.product(*[range(m) for m in dims]):
        y = list(x); y[i0] = x[i0] % (m0 // p)
        D2[(x[i0] % p,) + tuple(y)] = D[x]
    c = D2.sum(axis=0); R = p * D2 - c[None]
    g = next(g for g in range(2, p) if len({pow(g, j, p) for j in range(p - 1)}) == p - 1)
    Kshape = Kd; Kax = tuple(range(1, 1 + len(Kd)))
    found = []
    for u in range(p):
        Rs = np.roll(R, -u, axis=0)
        for eta in (1, -1):
            for z in itertools.product(*[range(m) for m in Kd]):
                if not (Rs[g % p] == eta * np.roll(Rs[1], z, axis=tuple(range(len(Kd))))).all(): continue
                if all((Rs[g * a % p] == eta * np.roll(Rs[a], z, axis=tuple(range(len(Kd))))).all() for a in range(p)):
                    oz = 1; zz = list(z)
                    while any(zz): zz = [(zz[i] + z[i]) % Kd[i] for i in range(len(Kd))]; oz += 1
                    fib = None
                    if eta == -1 and oz % 2 == 1:
                        fib = bool((p * np.roll(D2, -u, axis=0)[0] == c).all())
                    found.append((u, eta, z, oz, fib))
    return found
def run(src):
    tal = {}
    for name, dims, v, k, lam, D in src:
        n = k - lam
        if not is_sds(D, k, lam): print('NOT AN SDS', name, dims, v, k, lam); continue
        nf = factor(n); e = exponent(dims)
        T = None
        for p in nf: T = Dp(e, p) if T is None else T & Dp(e, p)
        T = sorted(T - {1}) if T else []
        okG = True; badch = 0; nt = 0
        for t in T[:MAXT]:
            Dt = mult(D, t); F = autocorr(Dt, D) - lam
            spec = np.abs(np.fft.fftn(F))
            FD = np.rint(np.fft.ifftn(np.fft.fftn(F) * np.fft.fftn(D)).real).astype(np.int64)
            if np.abs(spec - n).max() > 1e-6 or not (FD == n * Dt).all(): okG = False
            if gcd(v, n) > 1 and v <= 600: badch += channel_test(F, n, dims, list(nf)); nt += 1
        line = f"{name}\t{'x'.join(map(str, dims))}\t({v},{k},{lam})\tn={n}\t|T|={len(T)+1}\tthmG={'ok' if okG else 'FAIL'}"
        if nt: line += f"\tchannels(bad)={badch}"
        tal['thmG ' + ('ok' if okG else 'FAIL')] = tal.get('thmG ' + ('ok' if okG else 'FAIL'), 0) + 1
        if nt: tal['chan ' + ('ok' if badch == 0 else 'FAIL')] = tal.get('chan ' + ('ok' if badch == 0 else 'FAIL'), 0) + 1
        for p, a in nf.items():
            if len(nf) == 1 and p > 2 and v % p == 0 and (v // p) % p and v > p:
                fs = inertia_test(D, dims, p, n)
                line += f"\tINERTIA p={p} a={a} found={fs[:4]}{'...' if len(fs) > 4 else ''}"
                key = 'inertia ' + ('holds' if fs else 'FAILS'); tal[key] = tal.get(key, 0) + 1
        if nt or 'INERTIA' in line: print(line); sys.stdout.flush()
    print('TALLY', tal)
if __name__ == '__main__':
    src = list(load_objects()) + list(load_round_sets())
    print('sets loaded', len(src)); run(src)
