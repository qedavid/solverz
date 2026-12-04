"""Theorem R on the stored objects, independently (numpy FFT over U), on every split of every coordinate quotient
into prime-power components assigned to U or V (not only U = the m-primary part).  Classes:
  IN   : gcd(m,|V|)=1, |U|,|V| >= 2, every prime q | m self-conjugate mod lcm(expU, expV)_{q'}
  OUTA : gcd(m,|V|)=1 but some prime of m not self-conjugate
  OUTB : every prime of m self-conjugate but gcd(m,|V|) > 1
R: X_chi (chi != 1) one nonzero entry of modulus m; X_1 = b + eps*m*[h0]; |U| Q_y = sig_y^2 + m^2 N_y."""
import itertools, math, sys
from collections import Counter
import numpy as np
from ucom import *

TOL = 1e-6


def check(F, uax, vax, m):
    X = np.fft.fftn(F, axes=uax) if uax else F.astype(complex)
    usz = [F.shape[a] for a in uax]; vsz = [F.shape[a] for a in vax]
    oU = math.prod(usz)
    # move U axes first
    X = np.moveaxis(X, uax, list(range(len(uax)))).reshape(oU, -1)
    Fm = np.moveaxis(F, uax, list(range(len(uax)))).reshape(oU, -1)
    Ny = np.zeros(X.shape[1], dtype=int)
    for chi in range(1, oU):
        a = np.abs(X[chi])
        nz = np.nonzero(a > TOL)[0]
        if len(nz) != 1 or abs(a[nz[0]] - m) > TOL:
            return "chan"
        Ny[nz[0]] += 1
    x1 = np.rint(X[0].real).astype(int)
    vals = Counter(x1.tolist())
    if len(vals) != 2:
        return "x1"
    (v1, c1), (v2, c2) = sorted(vals.items())
    if v2 - v1 != m or (c1 != 1 and c2 != 1):
        return "x1"
    Q = (Fm.astype(int) ** 2).sum(axis=0); sig = Fm.sum(axis=0)
    if not np.array_equal(oU * Q, sig * sig + m * m * Ny):
        return "fibre"
    return None


if __name__ == "__main__":
    res = Counter(); objs_in = set(); examples = {}
    for name, (ms, v, k, lam, D) in objects():
        n = k - lam
        m = isqrt_exact(n) if n > 0 else None
        if not m or m < 2 or len(D) != k:
            continue
        pm = set(factor(m))
        for ds, inv in coord_quotients(ms):
            h = math.prod(ds)
            if h < 4 or h > 4096:
                continue
            comps = []  # (coord, p, p^a)
            for i, d in enumerate(ds):
                for p, a in factor(d).items():
                    comps.append((i, p, p ** a))
            F = np.zeros([c[2] for c in comps], dtype=np.int64)
            for x, sg in D.items():
                F[tuple(x[i] % q for i, p, q in comps)] += sg
            nc = len(comps)
            assigns = itertools.product((0, 1), repeat=nc) if nc <= 9 else \
                (tuple(1 if comps[j][1] in S else 0 for j in range(nc)) for r_ in range(len({c[1] for c in comps}) + 1)
                 for S in map(set, itertools.combinations(sorted({c[1] for c in comps}), r_)))
            for asg in assigns:  # 1 = U
                uax = [j for j in range(nc) if asg[j]]; vax = [j for j in range(nc) if not asg[j]]
                oU = math.prod(comps[j][2] for j in uax); oV = math.prod(comps[j][2] for j in vax)
                if oU < 2 or oV < 2:
                    continue
                L = math.lcm(*[comps[j][2] for j in range(nc)])
                sc = all(selfconj(q, L) for q in pm)
                cop = math.gcd(m, oV) == 1
                cls = "IN" if (sc and cop) else ("OUTA" if cop else ("OUTB" if sc else "OUTAB"))
                r = check(F, uax, vax, m)
                res[(cls, r)] += 1
                if cls == "IN":
                    objs_in.add(name)
                if r and (cls, r) not in examples:
                    examples[(cls, r)] = (name, ms, (v, k, lam), [comps[j][2] for j in uax], [comps[j][2] for j in vax])
    for kk in sorted(res, key=str):
        print(kk, res[kk])
    print("objects with an IN split:", len(objs_in))
    for kk, e in examples.items():
        print("example", kk, e)
