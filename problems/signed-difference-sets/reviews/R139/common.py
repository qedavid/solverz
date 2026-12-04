"""R139 helpers: signed sets in abelian groups Z_m1 x ... x Z_mr as numpy arrays."""
import itertools, re, os
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
OBJECTS = os.path.join(HERE, "..", "..", "objects")


def load_object(name):
    """Read objects/<name>.txt: header 'C3xC9 (v,k,lam)', then 'coords sign' lines."""
    with open(os.path.join(OBJECTS, name + ".txt")) as fh:
        lines = [ln.strip() for ln in fh if ln.strip()]
    head = lines[0]
    mods = tuple(int(x) for x in re.findall(r"C(\d+)", head.split("(")[0]))
    params = tuple(int(x) for x in re.findall(r"-?\d+", head[head.index("("):]))
    arr = np.zeros(mods, dtype=np.int64)
    for ln in lines[1:]:
        parts = ln.split()
        arr[tuple(int(x) for x in parts[:-1])] = 1 if parts[-1] == "+" else -1
    return mods, params, arr


def autocorr(arr):
    """All values sum_x D(x) D(x+g), by FFT (exact after rounding)."""
    f = np.fft.fftn(arr)
    return np.rint(np.fft.ifftn(f * np.conj(f)).real).astype(np.int64)


def sds_params(arr):
    """Return (v, k, lam) if arr is a signed difference set, else None."""
    assert set(np.unique(arr)) <= {-1, 0, 1}
    ac = autocorr(arr)
    zero = (0,) * arr.ndim
    k = int(ac[zero])
    assert k == int(np.count_nonzero(arr))
    rest = ac.copy().astype(object)
    vals = set(int(ac[idx]) for idx in itertools.product(*[range(m) for m in arr.shape]) if idx != zero)
    if len(vals) == 1:
        return (arr.size, k, vals.pop())
    return None


def autocorr_direct(arr):
    """Slow direct autocorrelation (cross-check of the FFT one)."""
    out = np.zeros(arr.shape, dtype=np.int64)
    for g in itertools.product(*[range(m) for m in arr.shape]):
        sh = arr
        for ax, s in enumerate(g):
            sh = np.roll(sh, -s, axis=ax)
        out[g] = int((arr * sh).sum())
    return out
