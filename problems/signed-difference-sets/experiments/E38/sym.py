"""Size the closing search with levels 0 and 1 restricted to scaling-orbit representatives (x_tomogol sym).
Usage: python scratch/tomo-lists/sym.py <cap> <id>..."""
import os
import subprocess
import sys

sys.path.insert(0, "solver")
import tomolat as L  # noqa: E402

BIN = os.path.abspath("scratch/tomo-lists/target2/release/x_tomogol.exe")


def scale(p, a, w):
    return tuple(w[a * i % p] for i in range(p))


def reps(p, W):
    R = sorted({min(scale(p, a, w) for a in range(1, p)) for w in W})
    return R


cap = sys.argv[1]
for id_ in sys.argv[2:]:
    a = L.info(id_)
    L.lists(a)
    p, W = a["p"], a["W"]
    path = f"scratch/tomo-lists/gol_{id_}.txt"
    L.dump(a, path)
    R = reps(p, W)
    idx = {w: i for i, w in enumerate(W)}
    assert all(r in idx for r in R)
    rp = f"scratch/tomo-lists/reps_{id_}.txt"
    open(rp, "w").write(" ".join(str(idx[r]) for r in R))
    out = subprocess.run([BIN, path, "sym", rp, cap], capture_output=True, text=True, check=True).stdout.split("\n")
    pairs = [ln for ln in out if ln and not ln.startswith("total") and not ln.startswith("CAP")]
    sizes = sorted(int(x.split()[0]) for x in pairs if x.split()[0].isdigit())
    print(id_, "p", p, "route", a["route"], "|W|", len(W), "|R|", len(R), "vnodes", a["vnodes"], "pairs", len(pairs),
          "max", sizes[-1] if sizes else None, [ln for ln in out if ln.startswith("total")][0], flush=True)
