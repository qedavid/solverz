"""Kill test for A1/A2: every f in {0,+-1}^(Z_(p^a) x V) with |chi(f)|^2 = n at all characters faithful on U,
enumerated through the images x_v of the slices in Z[zeta_(p^a)] (meet in the middle on exact norm sums and the
trivial character), then confinement tested on a preimage f directly. Own code."""
import itertools, math, sys, collections, time
import numpy as np

def cyclo_reduce(c, pa, p):
    """reduce integer poly c (len pa) mod Phi_(p^a); returns tuple len phi"""
    c = list(c); m = pa // p; phi = pa - m
    for e in range(pa - 1, phi - 1, -1):
        if c[e]:
            t = c[e]; c[e] = 0
            for i in range(p - 1):           # x^e = x^(e-phi) * x^phi, x^phi = -sum_{i<p-1} x^(i m)
                c[e - phi + i * m] -= t
    return tuple(c[:phi])

def setup(pa, p):
    phi = pa - pa // p
    imgs = {}
    for f in itertools.product((0, 1, -1), repeat=pa):
        x = cyclo_reduce(f, pa, p)
        if x not in imgs: imgs[x] = f
    X = list(imgs)
    units = [j for j in range(1, pa) if j % p]
    z = np.exp(2j * np.pi * np.arange(pa) / pa)
    E = np.array([[sum(xc * z[(j * c) % pa] for c, xc in enumerate(x)) for j in units] for x in X])  # embeddings
    # exact norm x * conj(x) mod Phi
    def mulconj(x):
        prod = [0] * pa
        for a_, xa in enumerate(x):
            if not xa: continue
            for b_, xb in enumerate(x):
                if xb: prod[(a_ - b_) % pa] += xa * xb
        return cyclo_reduce(prod, pa, p)
    N = [mulconj(x) for x in X]
    return X, imgs, units, E, N

def vchars(Vf):
    els = list(itertools.product(*[range(f) for f in Vf]))
    chars = list(itertools.product(*[range(f) for f in Vf]))
    C = np.array([[np.exp(2j * np.pi * sum(k * e / f for k, e, f in zip(ch, el, Vf))) for el in els] for ch in chars])
    return els, C

def run(p, a, Vf, ns, tol=1e-6, report_every=0):
    pa = p ** a
    X, imgs, units, E, N = setup(pa, p)
    els, C = vchars(Vf); m = len(els)
    h1 = m // 2 + m % 2; h2 = m - h1
    Narr = np.array(N); Xarr = np.array(X)
    out = {}
    for n in ns:
        t0 = time.time()
        # images with every conjugate norm <= n
        ok = np.all(np.abs(E) ** 2 <= n + tol, axis=1)
        idx = np.nonzero(ok)[0]
        def half(h):
            groups = collections.defaultdict(list)
            for tup in itertools.product(idx, repeat=h):
                li = np.array(tup, dtype=int)
                Ns = tuple(Narr[li].sum(axis=0)); Ts = tuple(Xarr[li].sum(axis=0))
                groups[(Ns, Ts)].append(tup)
            return groups
        G1 = half(h1); G2 = half(h2)
        target = np.zeros(len(N[0]), dtype=int); target[0] = n
        z = np.exp(2j * np.pi * np.arange(pa) / pa)
        def emb(T): return np.array([sum(tc * z[(j * c) % pa] for c, tc in enumerate(T)) for j in units])
        G2byN = collections.defaultdict(list)
        for (Ns, Ts), L in G2.items(): G2byN[Ns].append((Ts, emb(Ts), L))
        sols = []
        for (Ns1, Ts1), L1 in G1.items():
            need = tuple(target - np.array(Ns1))
            if need not in G2byN: continue
            e1 = emb(Ts1)
            for Ts2, e2, L2 in G2byN[need]:
                if not np.all(np.abs(np.abs(e1 + e2) ** 2 - n) < tol): continue
                A1 = np.array(L1, dtype=int).reshape(len(L1), h1); A2 = np.array(L2, dtype=int).reshape(len(L2), h2)
                # full check: for every character psi of V and embedding j
                Y1 = np.einsum('vk,tkj->tvj', C[:, :h1], E[A1])     # (t1, chars, units)
                Y2 = np.einsum('vk,tkj->tvj', C[:, h1:], E[A2])
                for i1 in range(len(A1)):
                    S = np.abs(Y1[i1][None] + Y2) ** 2
                    good = np.all(np.abs(S - n) < tol, axis=(1, 2))
                    for i2 in np.nonzero(good)[0]:
                        sols.append(tuple(A1[i1]) + tuple(A2[i2]))
        out[n] = (sols, X, imgs, els)
        print('n=%d: %d images ok, |G1|=%d |G2|=%d, solutions X: %d (%.1fs)' % (n, len(idx), len(G1), len(G2), len(sols), time.time() - t0), flush=True)
    return out

def confined(f, pa, p, F, els, Vf):
    """f: dict (u, vtuple) -> value. True if some u0 makes f P-periodic off (u0 + A) x V."""
    step = pa // F; tP = pa // p
    for u0 in range(step):
        if all(f[(u, v)] == f[((u + tP) % pa, v)] for u in range(pa) if (u - u0) % step for v in els):
            return True
    return False
