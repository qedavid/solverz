"""Load a stored SDS as an integer array D[u..., x...] on U x V (U = 2-parts, V = odd parts of the invariant factors)."""
import re, itertools, numpy as np, os
OBJ = os.path.join(os.path.dirname(__file__), '..', '..', '..', 'objects')
def load(name):
    with open(os.path.join(OBJ, name + '.txt')) as f:
        head = f.readline()
        mt = re.match(r"\s*(\S+)\s*\((-?\d+),(-?\d+),(-?\d+)\)", head)
        facs = [int(x) for x in mt.group(1).replace("C", "").split("x")]
        v, k, lam = int(mt.group(2)), int(mt.group(3)), int(mt.group(4))
        pts = [l.split() for l in f if l.strip()]
    two = [f & -f for f in facs]; odd = [f // t for f, t in zip(facs, two)]
    Uf = [t for t in two if t > 1]; Vf = [o for o in odd if o > 1]
    D = np.zeros(Uf + Vf, dtype=np.int64)
    for p in pts:
        c = [int(x) for x in p[:-1]]
        u = tuple(ci % t for ci, t in zip(c, two) if t > 1)
        x = tuple(ci % o for ci, o in zip(c, odd) if o > 1)
        D[u + x] += 1 if p[-1] == '+' else -1
    return dict(facs=facs, v=v, k=k, lam=lam, Uf=Uf, Vf=Vf, D=D)
def autocorr(A):
    F = np.fft.fftn(A)
    return np.rint(np.real(np.fft.ifftn(F * np.conj(F)))).astype(np.int64)
