"""Rows killed by the packing search on C9 orbits (P2, `PackSearch.lean`), written as Lean.

`packrows.py <rows.tsv> <max cost> [--dry]`: for each row (`id`, `key` columns) takes n = k - lam prime to v, a
generator t of C9's group M = the intersection of <p> mod exp G over the primes p | n (cyclic), s >= 0 with
s^2 = k + lam (v - 1), and runs a mirror of `PackSearch.packCheck` (classes of x -> t x numbered as `Indexed (Grp ms)`,
pass 1 minus classes, pass 2 zero classes, subset-sum and monotone cuts). Rows the mirror kills with cost
nodes * shifts * classes^2 at most <max cost> go to `lean/SignedDifferenceSets/PackRows/Part<i>.lean` (8 rows each),
and their settle lines to `scratch/w19/settle-tc.tsv`. `--dry` only prints. Standard library only.
"""
import csv
import math
import re
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PREFIX = "SignedDifferenceSets.PackRows"
SETTLE = ROOT / "scratch" / "w19" / "settle-tc.tsv"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
PART = 8
sys.setrecursionlimit(100000)


def primes(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def mult_gen(ms, n):
    """A generator of M (a subgroup of a cyclic <p>, so cyclic), or None when gcd(v, n) > 1."""
    v, e = math.prod(ms), math.lcm(*ms)
    if n < 1 or math.gcd(v, n) != 1:
        return None
    M = None
    for p in primes(n):
        S, x = set(), 1 % e
        while x not in S:
            S.add(x)
            x = x * p % e
        M = S if M is None else M & S
    if M is None:
        return 1
    for t in sorted(M):
        S, x = set(), 1 % e
        while x not in S:
            S.add(x)
            x = x * t % e
        if len(S) == len(M):
            return t if t > 0 else 1
    return None


def setup(ms, t):
    """Roots (ascending), class sizes and the weights at every nonzero root, as `packCheck` builds them."""
    v = math.prod(ms)

    def coords(i):
        c = []
        for m in reversed(ms):
            c.append(i % m)
            i //= m
        return c[::-1]

    def idx(c):
        i = 0
        for x, m in zip(c, ms):
            i = i * m + x
        return i

    C = [coords(i) for i in range(v)]
    lab = [-1] * v
    roots = []
    for x in range(v):
        if lab[x] >= 0:
            continue
        roots.append(x)
        y = x
        while lab[y] < 0:
            lab[y] = x
            y = idx([(a * t) % m for a, m in zip(C[y], ms)])
    pos = {r: i for i, r in enumerate(roots)}
    sizes = [0] * len(roots)
    for y in range(v):
        sizes[pos[lab[y]]] += 1
    Ws = []
    for g in roots:
        if g == 0:
            continue
        W = [[0] * len(roots) for _ in roots]
        for y in range(v):
            z = idx([(a + b) % m for a, b, m in zip(C[y], C[g], ms)])
            W[pos[lab[y]]][pos[lab[z]]] += 1
        Ws.append(W)
    return roots, sizes, Ws


def run(sizes, Ws, M, Z, mu, cap):
    """Mirror of `pass1`/`pass2`; returns (killed, nodes)."""
    n, nW = len(sizes), len(Ws)
    xs, part, nodes = [0] * n, [0] * nW, [0]

    def put(i, x):
        d = []
        for w, W in enumerate(Ws):
            dd = W[i][i] * x * x
            for a in range(n):
                if xs[a] and a != i:
                    dd += (W[a][i] + W[i][a]) * xs[a] * x
            part[w] += dd
            d.append(dd)
        xs[i] = x
        return d

    def unput(i, d):
        xs[i] = 0
        for w in range(nW):
            part[w] -= d[w]

    def reach(i, rem, avail):
        r = 1
        for j in range(i, n):
            if avail(j):
                r |= r << sizes[j]
        return (r >> rem) & 1

    def phase(i, rem, x, avail, nxt):
        nodes[0] += 1
        if nodes[0] > cap:
            raise TimeoutError
        if not reach(i, rem, avail):
            return True
        if any(p > mu for p in part):
            return True
        if i == n:
            return nxt()
        if avail(i):
            d = put(i, x)
            ok = phase(i + 1, rem - sizes[i], x, avail, nxt) if sizes[i] <= rem else True
            unput(i, d)
            if not ok:
                return False
        return phase(i + 1, rem, x, avail, nxt)

    res = phase(0, M, 2, lambda j: True,
                lambda: phase(0, Z, 1, lambda j: xs[j] == 0, lambda: any(p != mu for p in part)))
    return res, nodes[0]


def lst(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def block(rid, ms, k, lam, t, s, ncls, nodes):
    v = math.prod(ms)
    group = " × ".join(f"ZMod {m}" for m in ms)
    shape = lst(ms).replace(" ", "")
    lam_l = f"({lam})" if lam < 0 else str(lam)
    m, z, mu = (k - s) // 2, v - k, v - 2 * s + lam
    return f"""namespace {PREFIX}.N{rid}

/-! ### N{rid}: no ({v}, {k}, {lam}) SDS in {shape}

Open in Gordon's table (`SDS({v},{k},{lam},{shape})`, 2026-11-05).
P2 on the {ncls} classes of `x ↦ {t} x` (C9): `s = {s}`, `{m}` minus and `{z}` zero points,
`μ = {mu}`; the mirror visits {nodes} nodes.
-/

/-- N{rid}: no SDS ({v}, {k}, {lam}) in `{shape}`. -/
theorem not_hasSDS : ¬ HasSDS ({group}) {k} {lam_l} :=
  PackSearch.not_hasSDS_of_packRow (ms := {lst(ms)}) (t := {t}) (s := {s}) (by decide +kernel) _

end {PREFIX}.N{rid}
"""


def main(argv):
    max_cost = int(argv[1])
    dry = "--dry" in argv
    rows = []
    for rec in csv.DictReader(open(argv[0], encoding="utf-8"), delimiter="\t"):
        g = KEY.match(rec["key"])
        v, k, lam = int(g[1]), int(g[2]), int(g[3])
        ms = [int(x) for x in g[4].split(",")]
        t = mult_gen(ms, k - lam)
        s2 = k + lam * (v - 1)
        s = math.isqrt(max(s2, 0))
        if t is None or s * s != s2 or (k - s) % 2:
            print(rec["id"], rec["key"], "no C9 multiplier or not square")
            continue
        roots, sizes, Ws = setup(ms, t)
        n = len(roots)
        cap = max_cost // max(1, len(Ws) * n * n)
        try:
            killed, nodes = run(sizes, Ws, (k - s) // 2, v - k, v - 2 * s + lam, cap)
        except TimeoutError:
            print(rec["id"], rec["key"], f"t={t} classes={n}", "over cost")
            continue
        cost = nodes * len(Ws) * n * n
        print(rec["id"], rec["key"], f"t={t} classes={n} nodes={nodes} cost={cost}",
              "killed" if killed else "NOT KILLED", flush=True)
        if killed:
            rows.append((int(rec["id"][1:]), ms, k, lam, t, s, n, nodes))
    if dry:
        return
    rows.sort()
    for i in range(0, len(rows), PART):
        chunk = rows[i:i + PART]
        ids = textwrap.fill(f"No SDS for {', '.join('N' + str(r[0]) for r in chunk)}: the packing search on "
                            "C9 orbits (`PackSearch.PackRow`), checked by `decide +kernel`. Generated by "
                            "`solver/packrows.py`.", 100)
        path = ROOT / "lean" / PREFIX.replace(".", "/") / f"Part{i // PART:02d}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"""module

public import SignedDifferenceSets.PackSearch

/-!
# Packing-search kills, part {i // PART}

{ids}
-/

@[expose] public section

""" + "\n".join(block(*r) for r in chunk), encoding="utf-8", newline="\n")
    old = SETTLE.read_text(encoding="utf-8").splitlines() if SETTLE.exists() else []
    keep = [ln for ln in old if f"\t{PREFIX}." not in ln]
    new = [f"N{r[0]}\tnone\tpacking search on C9 orbits (PackRow, PackRows/Part{i // PART:02d})\t"
           f"{PREFIX}.N{r[0]}.not_hasSDS" for i, r in enumerate(rows)]
    SETTLE.write_text("\n".join(keep + new) + "\n", encoding="utf-8", newline="\n")
    print(len(rows), "rows written")


if __name__ == "__main__":
    main(sys.argv[1:])
