"""Lean row theorems for the ramified coset search (H117, `KroneckerDescent.lean`): open rows with a
prime quotient ZMod M, M odd and dividing or prime to n, where Kronecker descent fixes a translate of
the coset sums by x ↦ t x (t ≢ 1 of odd order r, every prime q | n equal to M or t ≡ q^e mod M), and
the coset search (`CosetSearch.valSearch`, recomputed by `a7rows.Search`) kills every such vector.

`rcosetrows.py write <targets> <folder> <part> [node cap]`: rows from `targets` (lines `<id> <M> <t>`)
into lean/SignedDifferenceSets/<folder>/Part<NN>.lean (never overwrites), one theorem per row through
`not_hasSDS_of_rcosetRow`; the form maps the row's first factor divisible by M onto ZMod M. A search
above the node cap (default a7rows.NODE_CAP) is split into slices.
Standard library only; Lean rechecks everything.
"""
import csv
import math
import re
import sys
from pathlib import Path

import a7rows
from a7rows import Search, cost, lean_int, lean_list, split, wrap
from orbitrows import prime_divisors

ROOT = Path(__file__).resolve().parent.parent
OPEN = "open"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")


def order(t, M):
    r, x = 1, t % M
    while x != 1:
        x, r = x * t % M, r + 1
    return r


def check(table, nid, M, t):
    """The row's certificate and search, or the reason it fails."""
    r = table[nid]
    if r["status"] != OPEN:
        return None, "not open"
    m = KEY.fullmatch(r["key"])
    v, k, lam, ms = int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]
    n = k - lam
    if n <= 0 or M == 2 or prime_divisors(M) != [M] or v % M:
        return None, "bad quotient"
    i = next((i for i, x in enumerate(ms) if x % M == 0), None)
    if i is None:
        return None, "no factor divisible by M"
    A = [0] * len(ms)
    A[i] = 1
    P = [0] * len(ms)
    P[i] = 1
    s = math.isqrt(k + lam * (v - 1))
    if s * s != k + lam * (v - 1):
        return None, "C1 fails"
    if t % M in (0, 1):
        return None, "t is 0 or 1 mod M"
    rr = order(t, M)
    if rr % 2 == 0:
        return None, "t has even order"
    for q in prime_divisors(n):
        if q != M and not any(t % M == pow(q, e, M) for e in range(M)):
            return None, f"t not a power of {q}"
    S = Search([M], v // M, k, lam, t, s)
    stats = [0, 0, 0]
    if not S.run(S.root(), stats):
        return None, "vector found"
    return dict(nid=nid, v=v, k=k, lam=lam, ms=ms, A=A, P=P, M=M, c=v // M, t=t, rr=rr, s=s,
                n=n, r=S.r, nodes=stats[0], iters=stats[1], leaves=stats[2], search=S,
                ds=[M]), "ok"


def theorem(g):
    nid, name = g["nid"], g["nid"].lower()
    grp = " × ".join(f"ZMod {m}" for m in g["ms"])
    args = (f"(ms := {lean_list(g['ms'])}) (A := {lean_list(g['A'])}) (P := {lean_list(g['P'])}) "
            f"(M := {g['M']}) (c := {g['c']}) (t := {g['t']}) (r := {g['rr']}) (s := {g['s']})")
    doc = (f"{nid}: H = ZMod {g['M']} (c = {g['c']}, n = {g['n']}), x ↦ {g['t']}x of order "
           f"{g['rr']}, {g['r']} classes, {g['nodes']} nodes")
    if cost([g["nodes"], g["iters"], g["leaves"]], g["r"]) <= a7rows.NODE_CAP:
        return [f"""{wrap(f"/-- {doc}. -/", "", "")}
theorem {name}_not_hasSDS : ¬ HasSDS ({grp}) {g['k']} {lean_int(g['lam'])} :=
{wrap(f"not_hasSDS_of_rcosetRow {args}", "  ", "    ")}
    (by decide +kernel) (by decide +kernel) _
"""]
    d, cuts = split(g)
    data = f"[{g['M']}] {g['c']} {g['k']} {lean_int(g['lam'])} {g['t']} {g['s']}"
    out = [f"""theorem {name}_slice{i} : cosetSlice {data} {d} {a} {b} = true := by
  decide +kernel
""" for i, (a, b) in enumerate(zip(cuts, cuts[1:]))]
    chain = "".join(f"      .cons {name}_slice{i} <|{chr(10)}" for i in range(len(cuts) - 1))
    out.append(f"""{wrap(f"/-- {doc}; split at depth {d} into {len(cuts) - 1} slices. -/", "", "")}
theorem {name}_not_hasSDS : ¬ HasSDS ({grp}) {g['k']} {lean_int(g['lam'])} :=
{wrap(f"not_hasSDS_of_rcosetRow {args}", "  ", "    ")}
    (by decide +kernel)
    (cosetSearch_of_slices (ds := [{g['M']}]) (c := {g['c']}) (k := {g['k']})
      (lam := {g['lam']}) (t := {g['t']}) (s := {g['s']}) (d := {d})
{wrap(lean_list(cuts[1:]), "      ", "        ")}
      (by decide +kernel) <|
{chain}      .single) _
""")
    return out


def write(path, folder, part):
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    rows = []
    for line in open(path, encoding="utf-8"):
        f = line.split()
        if not f:
            continue
        g, why = check(table, f[0], int(f[1]), int(f[2]))
        if g is None:
            raise ValueError(f"{f[0]}: {why}")
        rows.append(g)
        print(f"{g['nid']}: M = {g['M']}, t = {g['t']} (order {g['rr']}), {g['nodes']} nodes",
              flush=True)
    out = ROOT / "lean" / "SignedDifferenceSets" / folder / f"Part{part:02d}.lean"
    if out.exists():
        raise FileExistsError(out)
    out.parent.mkdir(exist_ok=True)
    body = chr(10).join(t for g in rows for t in theorem(g))
    text = f"""module

public import SignedDifferenceSets.KroneckerDescent

/-!
# Rows killed by the coset search on a ramified prime quotient (H117), part {part:02d}

{wrap(f"{len(rows)} open rows ({rows[0]['nid']} to {rows[-1]['nid']}), each closed by Kronecker "
       f"descent on a prime quotient ZMod M (`not_hasSDS_of_rcosetRow`: a translate of the coset "
       f"sums fixed by x ↦ t x, t of odd order, M ∣ n allowed) and the coset search (generated by "
       f"`solver/rcosetrows.py`).", "", "")}
-/

@[expose] public section

namespace SignedDifferenceSets.{folder}

set_option maxRecDepth 100000
-- one kernel check at a time (slices)
set_option Elab.async false

{body}
end SignedDifferenceSets.{folder}
"""
    out.write_text(text, encoding="utf-8", newline=chr(10))
    print(f"{out.name}: {len(rows)} rows, {sum(g['nodes'] for g in rows)} nodes")


if __name__ == "__main__":
    if sys.argv[1] == "write":
        if len(sys.argv) > 5:
            a7rows.NODE_CAP = int(sys.argv[5])
        write(sys.argv[2], sys.argv[3], int(sys.argv[4]))
