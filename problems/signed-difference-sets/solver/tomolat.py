"""I23 / WP2.3: line tomography rows on Z_p x Z_p with certified line lists (TomographyLattice.lean).

The line vectors: with a C10' multiplier t, orbSearch (as tomoquot.py); otherwise, for a prime q | n = k - lam
(q != p), the mod-q split of QuotSplit.lean on H = ZMod p (C24: per pair of character classes one side vanishes)
closed by Fincke.fpOK, whose leaf accepts a vector that fails the demands, is not centred, or is listed
(`lists_of_split`). The list W is what that enumeration finds (valid, centred), closed under h -> -h. The choice of
one vector per line is ruled out by ptOK or by tomoGoL (certificate of tomorows.py), sized by the Rust mirror
`x_tomogol` (node for node).

  python solver/tomolat.py lists <id>...        lists, node counts, verdicts (no files)
  python solver/tomolat.py write <id>...        also writes lean/SignedDifferenceSets/TomographyLatRows/N<id>.lean
Env: TSLICE (tomoGoL nodes per kernel check, default 6000), QS_SPLIT_CAP (fpGo nodes per check), TOMOGOL (binary).
Untrusted: Lean rechecks every list and search.
"""
import os
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import quotsplitrows as QS  # noqa: E402
import tomoquot as Q  # noqa: E402
import tomorows as T  # noqa: E402

DIR = "lean/SignedDifferenceSets/TomographyLatRows"
TSLICE = int(os.environ.get("TSLICE", 6000))
TOMOGOL = os.environ.get("TOMOGOL", "scratch/tomo-lists/target/release/x_tomogol.exe")
_CERTS = {}


def certs_fast(p):
    """tomorows.certs(p) with the rank test done incrementally (same vectors, same order)."""
    n, L = p * p, p + 1
    ws, ech = [], {}  # ech: pivot column -> reduced row
    for d in range(L):
        M = [[1 if T.line_idx(p, j, x) == t else 0 for x in range(n)] for j in range(d + 1, L) for t in range(p)]
        new = []
        for w in T.nullspace(M, n, p):
            f = [v % p for j in range(L) for v in T.push(p, j, w)]
            assert not any(f[(d + 1) * p:])
            if not any(f):
                continue
            g = list(f)
            for col, row in ech.items():
                if g[col]:
                    c = g[col]
                    g = [(u - c * v) % p for u, v in zip(g, row)]
            piv = next((i for i, v in enumerate(g) if v), None)
            if piv is None:
                continue
            inv = pow(g[piv], -1, p)
            g = [v * inv % p for v in g]
            for col in list(ech):
                if ech[col][piv]:
                    c = ech[col][piv]
                    ech[col] = [(u - c * v) % p for u, v in zip(ech[col], g)]
            ech[piv] = g
            new.append(w)
        ws.append(new)
    return ws


def certs(p):
    if p not in _CERTS:
        _CERTS[p] = certs_fast(p)
    return _CERTS[p]


def refl(p, y):
    return tuple(y[(p - i) % p] for i in range(p))


def info(id_):
    v, k, lam, ms, status = Q.row_of(id_)
    assert len(ms) == 2 and ms[0] == ms[1], ms
    p = ms[0]
    s = int(round((k + lam * (v - 1)) ** 0.5))
    assert s * s == k + lam * (v - 1)
    n = k - lam
    a = dict(id=id_, v=v, k=k, lam=lam, ms=ms, p=p, c=1, s=s, n=n, status=status, nc=(s % p == 0))
    md = None if a["nc"] else Q.mult_data(p, n)
    a["mult"] = md
    fac = Q.factor(abs(n)) if n else {}
    qs = sorted((q for q in fac if q != p), key=lambda q: (q % p != 1, -q))
    a["q"] = qs[0] if qs else None
    return a


class LatProblem(QS.Problem):
    """QuotSplit's problem on ZMod p with the accepting leaf `!vecOK || goodL p W`."""

    def __init__(self, p, q, k, lam, W=None):
        super().__init__([p], q, p * p, k, lam)
        self.p = p
        self.Wset = set(W or ())
        self.found = set()
        self.collect = W is None

    def vec_ok(self, y):
        return not QS.Problem.fails(self, y)

    def fails(self, y):
        if not self.vec_ok(y):
            return True
        if not T.m1ok(self.p, y):
            return True
        if self.collect:
            self.found.add(tuple(y))
            return True
        return tuple(y) in self.Wset


def lat_lists(a, cap=10 ** 9):
    """W by the lattice split (exact: rational LDL, integer levels, as the kernel) and per branch (bits, B, C, nodes)."""
    p, q = a["p"], a["q"]
    pr = LatProblem(p, q, a["k"], a["lam"])
    pr.classes(random.Random(1))
    br = []
    for bits, rows in pr.branches():
        E, B, C = pr.branch_cert(rows)
        ok, nodes, tests = pr.search(B, cap)
        assert ok
        br.append((bits, B, C, nodes))
    W = sorted(pr.found | {refl(p, y) for y in pr.found})
    # recheck with the final leaf: every branch accepts
    pr2 = LatProblem(p, q, a["k"], a["lam"], W)
    pr2.classes(random.Random(1))
    for (bits, B, C, nodes), (bits2, rows) in zip(br, pr2.branches()):
        ok, nodes2, _ = pr2.search(B, cap)
        assert ok and nodes2 == nodes
    return W, br, pr2


def lists(a):
    p, k, lam, s = a["p"], a["k"], a["lam"], a["s"]
    if a["mult"]:
        t, fs = a["mult"]
        orb, sz, reps, ex = Q.orb_data(p, t)
        W, vn = Q.orb_search(p, p, k, lam, s, orb, sz)
        a.update(route="orbit", t=t, fs=fs, orb=orb, sz=sz, reps=reps, ex=ex, W=sorted(W), vnodes=vn)
    else:
        W, br, pr = lat_lists(a)
        a.update(route="lattice", t=1, W=W, br=br, pr=pr, vnodes=sum(b[3] for b in br))
    return a


def dump(a, path):
    p = a["p"]
    ws = certs(p)
    R = [[T.row_of_w(p, a["s"], d, w) for w in ws[d]] for d in range(p + 1)]
    a["ws"], a["R"] = ws, R
    with open(path, "w") as f:
        f.write(f"{p} {a['s']} {a['c']}\n{len(a['W'])}\n")
        for y in a["W"]:
            f.write(" ".join(map(str, y)) + "\n")
        for d in range(p + 1):
            f.write(f"{len(R[d])}\n")
            for Ps, t in R[d]:
                f.write(f"{t} " + " ".join(" ".join(map(str, P)) for P in Ps) + "\n")


def close(a, cap=float(os.environ.get("GOLCAP", 2e9))):
    p, s, W = a["p"], a["s"], a["W"]
    pts = [g for g in range(p * p) if Q.pt_ok(p, s, W, g)]
    a["pt"] = pts[0] if pts else None
    if a["pt"] is not None:
        a["killed"] = True
        return a
    fd, path = tempfile.mkstemp(suffix=".txt", dir="scratch/tomo-lists")
    os.close(fd)
    dump(a, path)
    out = subprocess.run([os.path.abspath(TOMOGOL), path, "count", str(cap)], capture_output=True, text=True, check=True).stdout
    nodes, verdict = out.split()
    a["tnodes"], a["verdict"] = int(nodes), verdict
    a["killed"] = verdict == "KILLED"
    a["gol_file"] = path
    return a


def main():
    mode, ids = sys.argv[1], sys.argv[2:]
    for id_ in ids:
        a = info(id_)
        if a["nc"] or (not a["mult"] and not a["q"]):
            print(id_, "no route", flush=True)
            continue
        lists(a)
        close(a, cap=(1 if mode == "write" else float(os.environ.get("GOLCAP", 2e9))))
        print(id_, (a["v"], a["k"], a["lam"]), a["status"], "p", a["p"], "s", a["s"], "route", a["route"],
              "t", a["t"], "q", a.get("q") if a["route"] == "lattice" else "-", "|W|", len(a["W"]),
              "vnodes", a["vnodes"], "pt", a["pt"], "tnodes", a.get("tnodes"),
              "KILLED" if a["killed"] else a.get("verdict"), flush=True)
        if mode == "write" and a["pt"] is None:
            import tomolat_write
            print("  wrote", tomolat_write.write_row(a), flush=True)


if __name__ == "__main__":
    main()
