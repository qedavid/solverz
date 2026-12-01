"""Validation of tomolat.py's lists and closing (with the diagonal reduction, x_tomogol sym).
1. Lists equal to existing Lean rows' `w` (TomographyRows, TomographyQuotRows) where the multiplier matches.
2. Lattice lists equal to the plain DFS (tomoquot.in_search, centred rotations) on small p, and to
   scratch/tomo/vlat_<id>.txt (centred subset) for the open lattice rows.
3. exists rows: the reduced closing search finds a choice (not killed); settled none rows: killed.
Usage: python scratch/tomo-lists/validate.py"""
import os
import re
import subprocess
import sys

sys.path.insert(0, "solver")
import tomolat as L  # noqa: E402
import tomoquot as Q  # noqa: E402
import tomorows as T  # noqa: E402

BIN = os.path.abspath("scratch/tomo-lists/target/release/x_tomogol.exe")


def lean_w(path):
    txt = open(path, encoding="utf-8").read()
    m = re.search(r"def w : List \(List ℤ\) :=\n(.*?)\n\n", txt, re.S)
    nums = m.group(1)
    vecs = re.findall(r"\[([-\d,\s]+)\]", nums)
    return sorted(tuple(int(x) for x in v.split(",")) for v in vecs)


def sym(a):
    p, W = a["p"], a["W"]
    path = f"scratch/tomo-lists/val_{a['id']}.txt"
    L.dump(a, path)
    R = sorted({min(tuple(w[x * i % p] for i in range(p)) for x in range(1, p)) for w in W})
    idx = {w: i for i, w in enumerate(W)}
    rp = path + ".reps"
    open(rp, "w").write(" ".join(str(idx[r]) for r in R))
    out = subprocess.run([BIN, path, "sym", rp, "2e9"], capture_output=True, text=True, check=True).stdout
    return [ln for ln in out.split("\n") if ln.startswith("total")][0]


def main():
    res = []
    if "--verdicts" in sys.argv:
        verdicts()
        return
    # 1. existing Lean lists
    for id_, f in [("N346", "TomographyRows"), ("N348", "TomographyRows"), ("N354", "TomographyRows"),
                   ("N3044", "TomographyRows"), ("N3058", "TomographyRows"), ("N3068", "TomographyRows"),
                   ("N3072", "TomographyRows"), ("N3074", "TomographyRows"), ("N3104", "TomographyRows"),
                   ("N6724", "TomographyQuotRows"), ("N6742", "TomographyQuotRows"), ("N6744", "TomographyQuotRows")]:
        a = L.lists(L.info(id_))
        try:
            w = lean_w(f"lean/SignedDifferenceSets/{f}/{id_}.lean")
        except Exception as e:  # noqa: BLE001
            res.append(f"{id_} lean-w unreadable {e}")
            continue
        same = w == a["W"]
        sub = set(a["W"]) <= set(w)
        res.append(f"{id_} route {a['route']} t {a['t']} |W| {len(a['W'])} lean |w| {len(w)} equal {same} "
                   f"subset {sub}")
        print(res[-1], flush=True)
    # 2. lattice lists vs plain DFS (small p) and vlat files
    for id_ in ["N3", "N49", "N354", "N3090", "N6710"]:
        a = L.info(id_)
        a["mult"] = None
        L.lists(a)
        p = a["p"]
        if p <= 7:
            V0, _ = Q.in_search(p, p, a["k"], a["lam"], a["s"])
            ref = sorted({T.rot(p, r, v) for v in V0 for r in range(p) if T.m1ok(p, T.rot(p, r, v))})
            res.append(f"{id_} lattice q {a['q']} |W| {len(a['W'])} DFS |W| {len(ref)} equal {ref == a['W']}")
        else:
            res.append(f"{id_} lattice q {a['q']} |W| {len(a['W'])} (no DFS reference)")
        print(res[-1], flush=True)
    for id_ in ["N3042", "N3070", "N3102", "N6698", "N6720", "N6790"]:
        a = L.lists(L.info(id_))
        p = a["p"]
        V = [tuple(int(x) for x in ln.split()) for ln in open(f"scratch/tomo/vlat_{id_}.txt")]
        ref = sorted({y for y in V if T.m1ok(p, y)})
        res.append(f"{id_} lattice |W| {len(a['W'])} vlat |W| {len(ref)} equal {ref == a['W']}")
        print(res[-1], flush=True)
    verdicts()


def verdicts():
    res = []
    for id_ in ["N49", "N352", "N35840", "N346", "N348", "N354", "N3044", "N6724"]:
        a = L.info(id_)
        if a["nc"]:
            res.append(f"{id_} p | s: route not applicable")
            print(res[-1], flush=True)
            continue
        L.lists(a)
        res.append(f"{id_} {a['status']} route {a['route']} |W| {len(a['W'])} sym {sym(a)}")
        print(res[-1], flush=True)


if __name__ == "__main__":
    main()
