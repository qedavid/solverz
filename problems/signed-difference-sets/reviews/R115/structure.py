# Structure of the four sets: support, minus part, skewness, cross-constancy over index-3 subgroups.
import numpy as np, itertools
FILES = {"N14598": (3,3,3,9), "N14599": (3,3,27), "N14600": (3,9,9), "N14602": (9,27)}
def autoc(A):
    F = np.fft.fftn(A); return np.rint(np.real(np.fft.ifftn(F*np.conj(F)))).astype(int)
for nid, mods in FILES.items():
    D = np.load(f"{S}/{nid}.npy") if False else np.load(f"scratch/r-twins/{nid}.npy")
    S_ = (D != 0).astype(float); B = (D == -1).astype(float)
    a = autoc(S_); a0 = a.flat[0]; a.flat[0] = -999
    vals = sorted(set(a.flatten()) - {-999})
    b = autoc(B); b.flat[0] = -999
    # skew: S ∩ -S
    neg = np.roll(np.flip(S_, axis=tuple(range(len(mods)))), 1, axis=tuple(range(len(mods))))
    inter = int((S_ * neg).sum())
    # fixed point/antisymmetry of D: D(-x) vs D(x)
    Dneg = np.roll(np.flip(D, axis=tuple(range(len(mods)))), 1, axis=tuple(range(len(mods))))
    print(nid, "support autocorr values", vals[:8], "...", len(vals), "| S∩-S", inter,
          "| D(-x)=D(x) count", int(((D == Dneg) & (D != 0)).sum()), "| minus autocorr vals", sorted(set(b.flatten())-{-999}))
