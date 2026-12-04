"""R142: shared helpers (stored sets as numpy arrays, exact integer autocorrelation by FFT with rounding check)."""
import re
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]


def load(o):
    L = (ROOT / "objects" / f"{o}.txt").read_text().split("\n")
    head = L[0]
    dims = tuple(int(x) for x in re.findall(r"C(\d+)", head.split("(")[0]))
    v, k, lam = (int(x) for x in re.search(r"\((-?\d+),(-?\d+),(-?\d+)\)", head).groups())
    D = np.zeros(dims, dtype=np.int64)
    for line in L[1:]:
        p = line.split()
        if not p:
            continue
        x = tuple(int(a) for a in p[:-1])
        assert len(x) == len(dims) and D[x] == 0
        D[x] = {"+": 1, "-": -1}[p[-1]]
    return dims, v, k, lam, D


def autocorr(D):
    F = np.fft.fftn(D)
    A = np.fft.ifftn(F * np.conj(F)).real
    R = np.rint(A).astype(np.int64)
    assert np.abs(A - R).max() < 1e-6
    return R


def is_sds(D, k, lam):
    R = autocorr(D)
    z = tuple(0 for _ in D.shape)
    if int(np.abs(D).sum()) != k or R[z] != k:
        return False
    R2 = R.copy()
    R2[z] = lam
    return bool((R2 == lam).all())


def all_objects():
    out = []
    for f in sorted((ROOT / "objects").glob("O*.txt"), key=lambda p: int(p.stem[1:])):
        out.append(f.stem)
    return out
