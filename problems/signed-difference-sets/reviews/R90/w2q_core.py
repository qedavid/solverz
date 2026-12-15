"""W2Q core lemma, exhaustive on vectors fixed by x -> 2x: every integer F on H (odd order) with F(2x) = F(x), entries
in [-B, B], and flat autocorrelation n*delta + mu with n = 2 (mod 4) must have F(x) + F(-x) odd for all x != 0 and
sum F^2 = #odd entries (mod 4).  No gcd or multiplier hypothesis is used (the core needs only h odd, v2(n) = 1).
Characters are evaluated on orbit representatives (|chi(F)| is constant on <2>-orbits of characters)."""
import itertools, math, sys
import numpy as np


def orbits(ds):
    els = list(itertools.product(*[range(d) for d in ds]))
    idx = {x: i for i, x in enumerate(els)}
    seen, orbs = set(), []
    for x in els:
        if x in seen:
            continue
        o, y = [], x
        while y not in seen:
            seen.add(y); o.append(idx[y]); y = tuple(2 * a % d for a, d in zip(y, ds))
        orbs.append(o)
    return els, idx, orbs


def run(ds, B, chunk=200000):
    els, idx, orbs = orbits(ds)
    h = len(els)
    # character orbit representatives = same orbit structure on the dual (identify chi with element)
    reps = [o[0] for o in orbs if any(els[o[0]])]
    M = np.zeros((len(orbs), len(reps)), dtype=complex)
    for j, r in enumerate(reps):
        chi = els[r]
        for i, o in enumerate(orbs):
            M[i, j] = sum(np.exp(2j * np.pi * sum(c * a / d for c, a, d in zip(chi, els[x], ds))) for x in o)
    neg = [idx[tuple((-a) % d for a, d in zip(els[o[0]], ds))] for o in orbs]
    orb_of = {}
    for i, o in enumerate(orbs):
        for x in o:
            orb_of[x] = i
    negorb = [orb_of[x] for x in neg]
    sizes = np.array([len(o) for o in orbs])
    vals = np.arange(-B, B + 1)
    total = (2 * B + 1) ** len(orbs)
    flat_cnt = scope = viol = viol4 = 0
    ns = {}
    base = 2 * B + 1
    pw = base ** np.arange(len(orbs), dtype=np.int64)
    for start in range(0, total, chunk):
        I = np.arange(start, min(total, start + chunk), dtype=np.int64)
        A = (I[:, None] // pw[None, :]) % base - B
        Z = A @ M
        P = np.abs(Z) ** 2
        flat = np.all(np.abs(P - P[:, :1]) < 1e-6, axis=1)
        for a, p in zip(A[flat], P[flat, 0]):
            n = int(round(p))
            flat_cnt += 1
            if n % 4 != 2:
                continue
            scope += 1; ns[n] = ns.get(n, 0) + 1
            # parity: for each orbit O != {0}: F(O) + F(-O) odd
            ok = all((a[i] + a[negorb[i]]) % 2 == 1 for i, o in enumerate(orbs) if any(els[o[0]]))
            viol += not ok
            Q = int((sizes * a * a).sum()); odd = int((sizes * (a % 2)).sum())
            viol4 += (Q - odd) % 4 != 0
    return dict(group=ds, box=B, orbits=len(orbs), vectors=total, flat=flat_cnt, scope=scope, n=ns, parity_viol=viol, mod4_viol=viol4)


if __name__ == "__main__":
    for ds, B in [((7,), 6), ((23,), 8), ((31,), 3), ((47,), 8), ((49,), 4), ((73,), 2), ((89,), 2), ((7, 23), 2), ((7, 7), 1)]:
        print(run(ds, B), flush=True)
