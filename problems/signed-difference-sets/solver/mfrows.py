"""Lean row theorems for MF (hand-over H128/H144): the partial multiplier theorem on a quotient
`Grp ds` (`MultiplierPartial.not_hasSDS_of_mfRow`), then the coset search on a quotient `Grp es`.

`mfrows.py check`: recomputes each row's certificate (c, s, L, the point-mass search, the coset
search's cost) and prints it. `mfrows.py write <first part> <long.tsv>`: writes
lean/SignedDifferenceSets/MFRows/Part<NN>.lean for rows whose coset search costs at most LONG_CAP
node equivalents (split into slices above NODE_CAP, as `a7rows.py` does) and lists the rest in
<long.tsv>; settle lines go to scratch/mf/settle-mf.tsv. The rows are R59's (H91) 19 rows decided
end to end on the `pos`/`comp` routes (N3079's norm route is not in Lean). Standard library only;
Lean rechecks everything.
"""
import csv
import math
import re
import sys
from pathlib import Path

import a7rows
import slicemods
from a7rows import Search, cost, lean_int, lean_list, split, wrap

ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "lean" / "SignedDifferenceSets" / "MFRows"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
NODE_CAP = 15_000      # node equivalents per declaration (45k peaked 7–9 GB on Z221; 15k ~4 GB)
a7rows.NODE_CAP = NODE_CAP
PART_CAP = 600_000     # node equivalents per part file
LONG_CAP = 3_000_000   # rows above this go to the long list
# id: MF quotient ds and search quotient es (aligned with the key's factors), n₁, t, t'
ROWS = {
    "N11627": ([217], [7], 25, 5, 2), "N3475": ([127], [127], 37, 37, 2),
    "N11613": ([31], [31], 67, 67, 2), "N11930": ([221], [221], 25, 5, 2),
    "N16719": ([85], [85], 49, 7, 2), "N16735": ([85], [85], 49, 7, 2),
    "N21482": ([95], [95], 49, 7, 2), "N21489": ([95], [95], 49, 7, 2),
    "N33423": ([1, 1, 39], [1, 1, 39], 49, 7, 2), "N33424": ([1, 39], [1, 39], 49, 7, 2),
    "N39823": ([127], [127], 37, 37, 2), "N39838": ([127], [127], 37, 37, 2),
    "N45481": ([403], [403], 16, 2, 3), "N51500": ([143], [143], 25, 5, 2),
    "N55116": ([221], [221], 25, 5, 2), "N55154": ([221], [221], 25, 5, 2),
    "N57852": ([451], [451], 25, 5, 2), "N59261": ([1, 3, 51], [1, 3, 51], 25, 5, 2),
    "N59393": ([1, 1, 51], [1, 1, 51], 49, 7, 2),
}


def digits(x, ds):
    out = []
    for d in reversed(ds):
        out.append(x % d)
        x //= d
    return out[::-1]


def cycle_sizes(ds, t):
    """Sizes of the cycles of y ↦ t·y on Grp ds."""
    v = math.prod(ds)
    seen, sizes = [False] * v, []
    for x in range(v):
        if seen[x]:
            continue
        n, y = 0, x
        while not seen[y]:
            seen[y] = True
            n += 1
            y = sum(a * t % d * math.prod(ds[i + 1:]) for i, (a, d) in enumerate(zip(digits(y, ds), ds)))
        sizes.append(n)
    return sizes


def triv_go(L, m, zs, su=0, sq=0, ab=0):
    """`MF.trivGo`."""
    if not zs:
        return not (su == m and sq == m * m) or ab == m
    z = zs[0]
    for i in range(L + max(m, 0) + 1):
        x = i - L
        if m * m < sq + z * x * x:
            continue
        if not triv_go(L, m, zs[1:], su + z * x, sq + z * x * x, ab + z * abs(x)):
            return False
    return True


def primes(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]


def power_on(t, p, ds):
    o = math.prod(ds)
    return any(all(t % d == pow(p, f, d) % d for d in ds) for f in range(o))


def certificate(nid, key):
    v, k, lam, ms = KEY.fullmatch(key).groups()
    v, k, lam, ms = int(v), int(k), int(lam), [int(x) for x in ms.split(",")]
    ds, es, n1, t, t2 = ROWS[nid]
    n, h, e = k - lam, math.prod(ds), math.prod(es)
    c, c2, m = v // h, v // e, n // n1
    s = math.isqrt(k + lam * (v - 1))
    B = c * c * h - 2 * c * s + lam * c
    L = max(0, B // n1)
    ok = (len(ds) == len(ms) == len(es) and all(m_ % d == 0 for m_, d in zip(ms, ds))
          and all(d % e_ == 0 for d, e_ in zip(ds, es)) and v == c * h == c2 * e and n > 0
          and math.gcd(h, n) == 1 and n % n1 == 0 and math.gcd(t, h) == 1 and math.gcd(t, e) == 1
          and all(power_on(t, p, ds) for p in primes(n1)) and math.gcd(t2, h) == 1
          and all(power_on(t2, p, ds) for p in primes(m)) and s * s == k + lam * (v - 1)
          and B < n1 * (L + 1))
    if not ok:
        raise ValueError(f"{nid}: MFRow fails")
    if not (m >= 2 and (m == 2 or m * m <= h * (m - 2))):
        raise ValueError(f"{nid}: m out of range")
    if not triv_go(L, m, cycle_sizes(ds, t2)):
        P = Search(ds, m - 1, m * m, 0, t2, m)
        if not P.run(P.root(), [0, 0, 0]):
            return None
    S = Search(es, c2, k, lam, t, s)
    st = [0, 0, 0]
    run = S.run

    def capped(node, stats):
        if stats[0] > LONG_CAP:
            raise OverflowError
        return run(node, stats)
    S.run = capped
    try:
        found = not S.run(S.root(), st)
    except OverflowError:
        st, found = [math.inf, 0, 0], False
    S.run = run
    if found:
        raise ValueError(f"{nid}: the coset search finds a vector")
    return dict(nid=nid, v=v, k=k, lam=lam, ms=ms, ds=ds, es=es, c=c, c2=c2, n1=n1, m=m, L=L, t=t,
                t2=t2, s=s, r=S.r, nodes=st[0], iters=st[1], leaves=st[2], search=S,
                cost=cost(st, S.r))


def wrap_kept(text, first, rest):
    """`wrap` that never breaks inside `x := y` or `ZMod n` (the kept spaces cost at most 2 columns each)."""
    kept = text.replace(" := ", ":=§").replace("ZMod ", "ZMod¶")
    return wrap(kept, first, rest, width=84).replace(":=§", " := ").replace("ZMod¶", "ZMod ")


def theorem(g):
    nid, name = g["nid"], g["nid"].lower()
    grp = " × ".join(f"ZMod {m}" for m in g["ms"])
    hd = " × ".join(f"ZMod {d}" for d in g["ds"] if d > 1)
    he = " × ".join(f"ZMod {d}" for d in g["es"] if d > 1)
    args = (f"(ms := {lean_list(g['ms'])}) (ds := {lean_list(g['ds'])}) (es := {lean_list(g['es'])}) "
            f"(c := {g['c']}) (c₂ := {g['c2']}) (n₁ := {g['n1']}) (L := {g['L']}) (t := {g['t']}) "
            f"(t' := {g['t2']}) (s := {g['s']})")
    doc = (f"{nid}: MF on {hd} (c = {g['c']}, n₁ = {g['n1']}, m = {g['m']}, L = {g['L']}, x ↦ {g['t']}x; "
           f"S by x ↦ {g['t2']}x), coset search on {he} (c = {g['c2']}): {g['r']} classes, "
           f"{g['nodes']} nodes")
    head = f"theorem {name}_not_hasSDS : ¬ HasSDS ({grp}) {g['k']} {lean_int(g['lam'])} :="
    if g["cost"] <= NODE_CAP:
        return [f"""{wrap_kept(f"/-- {doc}. -/", "", "")}
{head}
  not_hasSDS_of_mfRow
{wrap_kept(args, "    ", "    ")}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) _
"""]
    d, cuts = split(dict(nid=nid, search=g["search"]))
    data = f"{lean_list(g['es'])} {g['c2']} {g['k']} {lean_int(g['lam'])} {g['t']} {g['s']}"
    out = [f"""theorem {name}_slice{i} : cosetSlice {data} {d} {a} {b} = true := by
  decide +kernel
""" for i, (a, b) in enumerate(zip(cuts, cuts[1:]))]
    chain = "".join(f"      .cons {name}_slice{i} <|\n" for i in range(len(cuts) - 1))
    out.append(f"""{wrap_kept(f"/-- {doc}; split at depth {d} into {len(cuts) - 1} slices. -/", "", "")}
{head}
  not_hasSDS_of_mfRow
{wrap_kept(args, "    ", "    ")}
    (by decide +kernel) (by decide +kernel)
    (cosetSearch_of_slices (ds := {lean_list(g['es'])}) (c := {g['c2']}) (k := {g['k']})
      (lam := {g['lam']}) (t := {g['t']}) (s := {g['s']}) (d := {d})
{wrap(lean_list(cuts[1:]), "      ", "        ")}
      (by decide +kernel) <|
{chain}      .single) _
""")
    return out


def rows():
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    out = []
    for nid in ROWS:
        if table[nid]["status"] != "open":
            continue
        g = certificate(nid, table[nid]["key"])
        if g is None:
            print(f"{nid}: a nontrivial S survives both point-mass searches; left out", file=sys.stderr)
            continue
        out.append(g)
    return sorted(out, key=lambda g: (g["cost"], int(g["nid"][1:])))


def main_check():
    for g in rows():
        print(f"{g['nid']} ds={g['ds']} es={g['es']} c={g['c']} c2={g['c2']} n1={g['n1']} m={g['m']} "
              f"L={g['L']} t={g['t']} t'={g['t2']} s={g['s']} r={g['r']} nodes={g['nodes']} "
              f"cost={g['cost']:.0f}")


def main_write(first, long_path):
    good, long = [], []
    for g in rows():
        (good if g["cost"] <= LONG_CAP else long).append(g)
    parts, cur, acc = [], [], 0.0
    for g in good:
        if cur and acc + g["cost"] > PART_CAP:
            parts.append(cur)
            cur, acc = [], 0.0
        cur.append(g)
        acc += g["cost"]
    if cur:
        parts.append(cur)
    OUT_DIR.mkdir(exist_ok=True)
    settle = []
    for j, part in enumerate(parts):
        num = first + j
        path = OUT_DIR / f"Part{num:02d}.lean"
        if path.exists():
            raise FileExistsError(path)
        body = "\n".join(t for g in part for t in theorem(g))
        text = f"""module

public import SignedDifferenceSets.MultiplierPartial

/-!
# Rows killed by the partial multiplier theorem on a quotient (MF), part {num:02d}

{wrap(f"{len(part)} open rows ({', '.join(g['nid'] for g in part)}), each closed by "
       f"`not_hasSDS_of_mfRow` (generated by `solver/mfrows.py`).", "", "")}
-/

@[expose] public section

namespace SignedDifferenceSets.MFRows

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

{body}
end SignedDifferenceSets.MFRows
"""
        path.write_text(text, encoding="utf-8", newline="\n")
        slicemods.split(path)
        for g in part:
            settle.append(f"{g['nid']}\tnone\tC50 (MF: the partial multiplier theorem on a quotient, F2; Review R59); "
                          f"checked in Lean, MFRows Part{num:02d}\tSignedDifferenceSets.MFRows."
                          f"{g['nid'].lower()}_not_hasSDS")
        print(f"Part{num:02d}: {len(part)} rows, cost {sum(g['cost'] for g in part):.0f}")
    (ROOT / "scratch" / "mf").mkdir(parents=True, exist_ok=True)
    (ROOT / "scratch" / "mf" / "settle-mf.tsv").write_text("".join(s + "\n" for s in settle), encoding="utf-8",
                                                          newline="\n")
    Path(long_path).write_text("".join(f"{g['nid']}\t{g['cost']:.0f}\n" for g in long), encoding="utf-8",
                               newline="\n")
    print(f"{len(good)} rows in {len(parts)} parts; {len(long)} long")


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    if sys.argv[1] == "check":
        main_check()
    elif sys.argv[1] == "write":
        main_write(int(sys.argv[2]), sys.argv[3])
