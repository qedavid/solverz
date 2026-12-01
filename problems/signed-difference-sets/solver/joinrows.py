"""Lean row theorems for the join's rows with U = C₂ (H139, "join empty", |U| = 2): the contraction
c and the channel X of order 2 on V each have a translate constant on the cycles of a generator t
of the multipliers (C10; `IsSDS.exists_translate_fixed_twist`); `ChannelJoin.lean` checks that the
coset search lists them all (`cosetListCheck`, lists `Lc` for (k, λ, s) and `Lx` for (n, 0, √n))
and that no pairing of an entry of each with a relative shift γ meets D ∈ {0, ±1} in every column
(`(c ± X)/2`) with k marked elements (`join1`).

`joinrows.py lists <ds> <c> <k> <lam> <t> <s>`: the list (shifted class values) by `a7rows.Search`.
`joinrows.py check <id>`: lists and the join for one row, with counts.
`joinrows.py write <ids file> <first part>`: parts lean/SignedDifferenceSets/ChannelJoinRows/.
Standard library only; Lean rechecks everything.
"""
import ast
import csv
import math
import re
import sys
from pathlib import Path

import a7rows
from a7rows import Search, cost, cycles, digits, insertion_sort, lean_int, lean_list, number, wrap
from orbitrows import generator, prime_divisors

ROOT = Path(__file__).resolve().parent.parent
FOLDER = "ChannelJoinRows"
# node equivalents per declaration (~0.12 MB each on top of ~2.5 GB)
NODE_CAP = 15_000
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")


def leaves(S):
    """Every leaf of `valSearch` that meets the demands and every correlation (`valSearchL`'s
    list), as shifted class values in class order."""
    out = []

    def go(node):
        i, rem, pre, su, sq, ab, mm = node
        if i == S.r:
            k = S.k
            if su == S.ST and sq == S.QN and ab <= k and k <= mm and (k - ab) % 2 == 0:
                xs = [u - S.c for u in pre]
                if not any(S.corr(W, xs) != S.T for W in S.Ws):
                    out.append(list(pre))
            return
        for ch in S.children(node):
            if ch is not None:
                go(ch)

    go(S.root())
    return out


def vec(ds, t, c, us):
    """The vector on Grp ds's numbers of the entry `us` (`entryVal`)."""
    lab, roots, cls = cycles(ds, t)
    order = [r for r, _ in insertion_sort(cls)]
    val = dict(zip(order, us))
    return [val[lab[y]] - c for y in range(math.prod(ds))]


def add_idx(ds):
    v = math.prod(ds)
    return lambda y, g: number([(a + b) % d for a, b, d in zip(digits(y, ds), digits(g, ds), ds)], ds)


def join1(ds, k, vc_list, vx_list):
    """True when every (entry, entry, γ) fails a column or the count k (`join1`)."""
    v, add = math.prod(ds), add_idx(ds)
    for fc in vc_list:
        for fx in vx_list:
            for g in range(v):
                cols = [(fc[y], fx[add(y, g)]) for y in range(v)]
                if all(abs(a + b) <= 2 and abs(a - b) <= 2 and (a + b) % 2 == 0 for a, b in cols) \
                        and sum(max(abs(a), abs(b)) for a, b in cols) == k:
                    return False
    return True


def row_data(table, nid):
    r = table[nid]
    m = KEY.fullmatch(r["key"])
    v, k, lam, ms = int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]
    n = k - lam
    primes = [p for p in prime_divisors(v) if n % p == 0]
    ds = []
    for a in ms:
        for p in primes:
            while a % p == 0:
                a //= p
        ds.append(a)
    o = math.prod(ds)
    s, s2 = math.isqrt(k + lam * (v - 1)), math.isqrt(n)
    i = next(j for j, x in enumerate(ms) if x % 2 == 0)
    if (v != 2 * o or lam < 0 or s * s != k + lam * (v - 1) or s2 * s2 != n or math.gcd(o, n) != 1
            or ds[i] % 2 == 0 or r["status"] != "open"):
        raise ValueError(f"{nid}: not a |U| = 2 row")
    t = generator(ds, n)
    return dict(nid=nid, v=v, k=k, lam=lam, n=n, ms=ms, ds=ds, c=2, t=t, s=s, s2=s2,
                as_=[1 if j == i else 0 for j in range(len(ms))],
                us=[ds[i] if j == i else 0 for j in range(len(ms))])


def check(table, nid):
    g = row_data(table, nid)
    Sc = Search(g["ds"], 2, g["k"], g["lam"], g["t"], g["s"])
    Sx = Search(g["ds"], 2, g["n"], 0, g["t"], g["s2"])
    Lc, Lx = leaves(Sc), leaves(Sx)
    st_c, st_x = [0, 0, 0], [0, 0, 0]
    Sc.run(Sc.root(), st_c)
    Sx.run(Sx.root(), st_x)
    ok = join1(g["ds"], g["k"], [vec(g["ds"], g["t"], 2, u) for u in Lc],
               [vec(g["ds"], g["t"], 2, u) for u in Lx])
    g.update(Lc=Lc, Lx=Lx, nodes_c=st_c[0], nodes_x=st_x[0], killed=ok, Sc=Sc, Sx=Sx)
    return g


def list_thm(name, tag, ds, k, lam, t, s, lname, S):
    """`{name}_{tag}`: the list search on V, split into slices when it is large."""
    head = f"theorem {name}_{tag} :\n    onGrp {ds} (fun v add =>\n      cosetListCheck v add 2 {k} {lean_int(lam)} {t} {s} {lname}) = true"
    st = [0, 0, 0]
    S.run(S.root(), st)
    if cost(st, S.r) <= NODE_CAP:
        return f"{head} := by\n  decide +kernel\n"
    a7rows.NODE_CAP = NODE_CAP
    d, cuts = a7rows.split({"search": S, "nid": name})
    data = f"{ds} 2 {k} {lean_int(lam)} {t} {s} {lname} {d}"
    out = [f"theorem {name}_{tag}_slice{i} : cosetListSlice {data} {a} {b} = true := by\n  decide +kernel\n"
           for i, (a, b) in enumerate(zip(cuts, cuts[1:]))]
    chain = "".join(f"      .cons {name}_{tag}_slice{i} <|\n" for i in range(len(cuts) - 1))
    out.append(f"""{head} :=
  cosetList_of_slices (d := {d})
{wrap(lean_list(cuts[1:]), "    ", "      ")}
    (by decide +kernel) <|
{chain}      .single
""")
    return "\n".join(out)


def theorem(g):
    name = g["nid"].lower()
    grp = " × ".join(f"ZMod {m}" for m in g["ms"])
    ds = lean_list(g["ds"])
    lc = wrap(lean_list([lean_list(u) for u in g["Lc"]]), "  ", "    ")
    lx = wrap(lean_list([lean_list(u) for u in g["Lx"]]), "  ", "    ")
    vlc = wrap(lean_list([lean_list(vec(g["ds"], g["t"], 2, u)) for u in g["Lc"]]), "  ", "    ")
    vlx = wrap(lean_list([lean_list(vec(g["ds"], g["t"], 2, u)) for u in g["Lx"]]), "  ", "    ")
    doc = (f"{g['nid']}: V = {' × '.join(f'ZMod {d}' for d in g['ds'])}, x ↦ {g['t']}x; "
           f"{len(g['Lc'])} contractions ({g['nodes_c']} nodes), {len(g['Lx'])} channels "
           f"({g['nodes_x']} nodes)")
    return f"""{wrap(f"/-- {doc}. -/", "", "")}
def {name}Lc : List (List ℕ) :=
{lc}

/-- {g['nid']}'s fixed channels of order 2. -/
def {name}Lx : List (List ℕ) :=
{lx}

{list_thm(name, "lc", ds, g['k'], g['lam'], g['t'], g['s'], name + "Lc", g['Sc'])}
{list_thm(name, "lx", ds, g['n'], 0, g['t'], g['s2'], name + "Lx", g['Sx'])}
def {name}VLc : List (List ℤ) :=
{vlc}

def {name}VLx : List (List ℤ) :=
{vlx}

theorem {name}_vlc :
    onGrp {ds} (fun v add =>
      decide ({name}Lc.map (vecOf v add {g['t']} 2) = {name}VLc)) = true := by
  decide +kernel

theorem {name}_vlx :
    onGrp {ds} (fun v add =>
      decide ({name}Lx.map (vecOf v add {g['t']} 2) = {name}VLx)) = true := by
  decide +kernel

theorem {name}_joinv :
    onGrp {ds} (fun v add => join1V v add {g['k']} {name}VLc {name}VLx) = true := by
  decide +kernel

theorem {name}_join :
    onGrp {ds} (fun v add => join1 v add {g['t']} 2 {g['k']} {name}Lc {name}Lx) = true :=
  onGrp_join1_of_vecs {name}_vlc {name}_vlx {name}_joinv

theorem {name}_not_hasSDS : ¬ HasSDS ({grp}) {g['k']} {lean_int(g['lam'])} :=
  not_hasSDS_of_join1Row (ms := {lean_list(g['ms'])}) (ds := {ds})
    (as := {lean_list(g['as_'])}) (us := {lean_list(g['us'])})
    (k := {g['k']}) (n := {g['n']}) (t := {g['t']}) (s := {g['s']}) (s₂ := {g['s2']})
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) {name}_lc {name}_lx {name}_join _
"""



def split_join(s):
    """One declaration per contraction entry for the join on vectors (`onGrp_join1V_cons`):
    a single `join1V` declaration holds too much kernel memory (N8191: over 16 GB)."""
    for name in re.findall(r"theorem (n\d+)_joinv", s):
        m = re.search(rf"def {name}VLc : List \(List ℤ\) :=\n(.*?)\n\n", s, re.S)
        vl = ast.literal_eval(m[1].strip())
        defs = "\n".join(f"def {name}VLc{i} : List ℤ :=\n{wrap(lean_list(v), '  ', '    ')}\n"
                         for i, v in enumerate(vl))
        lst = wrap(lean_list([f"{name}VLc{i}" for i in range(len(vl))]), "  ", "    ")
        s = s.replace(m[0], f"{defs}\ndef {name}VLc : List (List ℤ) :=\n{lst}\n\n")
        mj = re.search(rf"theorem {name}_joinv :\n    onGrp (\[[\d, ]+\]) \(fun v add => join1V v add "
                       rf"(\d+) {name}VLc {name}VLx\) = true := by\n  decide \+kernel\n", s)
        ds, k = mj[1], mj[2]
        jv = "\n".join(f"theorem {name}_jv{i} :\n    onGrp {ds} (fun v add => join1V v add {k} "
                       f"[{name}VLc{i}] {name}VLx) = true := by\n  decide +kernel\n"
                       for i in range(len(vl)))
        chain = "".join(f"    onGrp_join1V_cons {name}_jv{i} <|\n" for i in range(len(vl)))
        s = (s[:mj.start()] + f"{jv}\ntheorem {name}_joinv :\n    onGrp {ds} (fun v add => join1V "
             f"v add {k} {name}VLc {name}VLx) = true :=\n{chain}    onGrp_join1V_nil (by decide)\n"
             + s[mj.end():])
    return s


def write(table, ids, first):
    rows = []
    for nid in ids:
        g = check(table, nid)
        if not g["killed"]:
            raise ValueError(f"{nid}: the join pairs up")
        rows.append(g)
        print(nid, len(g["Lc"]), g["nodes_c"], len(g["Lx"]), g["nodes_x"], flush=True)
    out_dir = ROOT / "lean" / "SignedDifferenceSets" / FOLDER
    path = out_dir / f"Part{first:02d}.lean"
    if path.exists():
        raise FileExistsError(path)
    out_dir.mkdir(exist_ok=True)
    body = "\n".join(theorem(g) for g in rows)
    text = f"""module

public import SignedDifferenceSets.ChannelJoin

/-!
# Rows with U = C₂ whose contraction and channel of order 2 do not join, part {first:02d}

{wrap(f"{len(rows)} open rows ({', '.join(g['nid'] for g in rows)}), each closed by "
       f"`not_hasSDS_of_join1Row`: the lists of fixed contractions and fixed channels (complete by "
       f"`cosetListCheck`) admit no pair and shift meeting every column and the count k "
       f"(generated by `solver/joinrows.py`).", "", "")}
-/

@[expose] public section

namespace SignedDifferenceSets.{FOLDER}

open CosetSearch

set_option maxRecDepth 100000
set_option Elab.async false

{body}
end SignedDifferenceSets.{FOLDER}
"""
    path.write_text(split_join(text), encoding="utf-8", newline="\n")
    print(f"Part{first:02d}: {len(rows)} rows")


def main():
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    if sys.argv[1] == "write":
        write(table, open(sys.argv[2], encoding="utf-8").read().split(), int(sys.argv[3]))
    elif sys.argv[1] == "check":
        for nid in sys.argv[2:]:
            g = check(table, nid)
            print(nid, g["ds"], "t", g["t"], "Lc", len(g["Lc"]), "nodes", g["nodes_c"], "Lx", len(g["Lx"]),
                  "nodes", g["nodes_x"], "killed", g["killed"], flush=True)


if __name__ == "__main__":
    main()
