"""Lean rows for the real level on a C2 x C2 x V quotient (G2's real-level join, R74, R80): the contraction X0 and the
twists X1, X2, X3 by two coordinate characters of U and their sum, each a signed translate of a list entry (C10;
`exists_translate_fixed_twist`), must meet `fullPt` (X0 ± X1 ± X2 ± X3 = 4 · coset sums of Φ) at every point.

`kleinjoinrows.py check <id> ...`: lists and the join for each row, with costs.
`kleinjoinrows.py write <part> <id> ...`: lean/SignedDifferenceSets/KleinJoinRows/Part<part>.lean; with --settle the
settle lines are appended to scratch/w19/settle-g2b.tsv. Standard library only; Lean rechecks everything.
"""
import json
import math
import sys
from pathlib import Path

import a7rows
from a7rows import Search, cost, lean_int, lean_list, wrap
from joinrows import add_idx, leaves, vec

ROOT = Path(__file__).resolve().parent.parent
FAM = ROOT / "scratch" / "w19" / "fam" / "families.tsv"
FOLDER = "KleinJoinRows"
SETTLE = ROOT / "scratch" / "w19" / "settle-g2b.tsv"
NODE_CAP = 15_000


def fam_rows():
    out = {}
    with open(FAM, encoding="utf-8") as f:
        head = f.readline().rstrip("\n").split("\t")
        for line in f:
            r = dict(zip(head, line.rstrip("\n").split("\t")))
            out[r["id"]] = (int(r["v"]), int(r["k"]), int(r["lam"]), json.loads(r["group"]))
    return out


def full_pt(C, a, b, c, d):
    ss = (a + b + c + d, a + b - c - d, a - b + c - d, a - b - c + d)
    return all(x % 4 == 0 and -4 * C <= x <= 4 * C for x in ss)


def pair_pt(C, a, b):
    return (a - b) % 2 == 0 and abs(a + b) <= 4 * C and abs(a - b) <= 4 * C


def buckets(A):
    Bk = {}
    for a in A:
        Bk.setdefault(tuple(x % 4 for x in a), []).append(a)
    return Bk


def klein_join(ds, C, VL0, VL1):
    """`joinB` for every E0 (its candidates, buckets by residues mod 4): True when no choice meets
    `fullPt`; also the number of pair and bucket tests."""
    v, add = math.prod(ds), add_idx(ds)
    T = [[tau * E[add(y, g)] for y in range(v)] for E in VL1 for g in range(v) for tau in (1, -1)]
    ops = 0
    pair = lambda a, b: all(pair_pt(C, x, y) for x, y in zip(a, b))
    for E0 in VL0:
        A = [t for t in T if pair(E0, t)]
        Bk = buckets(A)
        ops += len(T)
        for a1 in A:
            for a2 in A:
                ops += 1
                if not pair(a1, a2):
                    continue
                r = tuple((-(e + x + y)) % 4 for e, x, y in zip(E0, a1, a2))
                for a3 in Bk.get(r, []):
                    ops += 1
                    if pair(a1, a3) and pair(a2, a3) and all(full_pt(C, *w) for w in zip(E0, a1, a2, a3)):
                        return False, ops
    return True, ops


CHUNK = 1500  # pair and bucket tests per declaration of the join


def jb_proof(name, i, c, E0, A):
    """`{name}_jb{i}`: `joinB` split over the first candidate (`joinBO`, chunks of at most CHUNK tests)."""
    pair = lambda a, b: all(pair_pt(c, x, y) for x, y in zip(a, b))
    Bk = buckets(A)
    costs = []
    for a1 in A:
        t = len(A)
        for a2 in A:
            if pair(a1, a2):
                t += len(Bk.get(tuple((-(e + x + y)) % 4 for e, x, y in zip(E0, a1, a2)), []))
        costs.append(t)
    cuts, acc = [0], 0
    for j, t in enumerate(costs):
        if acc + t > CHUNK and j > cuts[-1]:
            cuts.append(j)
            acc = 0
        acc += t
    cuts.append(len(A))
    args = f"{c} {name}V0_{i}"
    tail = f"{name}A{i} {name}B{i}"
    out = []
    for k, (a, b) in enumerate(zip(cuts, cuts[1:])):
        out.append(f"theorem {name}_jc{i}_{k} :\n    joinBO {args} (({name}A{i}.drop {a}).take {b - a}) {tail} = true := by\n"
                   f"  decide +kernel\n\n")
    out.append(f"theorem {name}_jz{i} : joinBO {args} ({name}A{i}.drop {len(A)}) {tail} = true := by\n"
               f"  decide +kernel\n\n")
    proof = f"{name}_jz{i}"
    for k in reversed(range(len(cuts) - 1)):
        proof = f"(joinBO_drop_step {name}_jc{i}_{k}\n      {proof})"
    out.append(f"theorem {name}_jb{i} : joinB {args} {tail} = true :=\n  joinB_of_joinBO {proof}\n")
    return "".join(out)


def multiplier(ds, n, p):
    """C10's t (as `CosetRow` checks it): a power of every prime q | n modulo lcm(ds). p if it is one, else the element
    of largest order in the intersection of the groups <q> (2 always divides n = 4m², so p alone is not enough)."""
    L = math.lcm(*ds)
    if L == 1:
        return p
    qs = [q for q in range(2, n + 1) if n % q == 0 and all(q % r for r in range(2, math.isqrt(q) + 1))]
    common = set.intersection(*({pow(q, f, L) for f in range(L)} for q in qs))
    if p % L in common:
        return p
    order = lambda a: next(e for e in range(1, L + 1) if pow(a, e, L) == 1)
    return max(sorted(common), key=order)


def row_data(R, nid):
    v, k, lam, ms = R[nid]
    n = k - lam
    m = math.isqrt(n // 4)
    assert 4 * m * m == n
    p = min(d for d in range(2, m + 1) if m % d == 0)
    ds = [a // (a & -a) for a in ms]
    U = v // math.prod(ds)
    ev = [i for i, a in enumerate(ms) if a % 2 == 0]
    assert len(ev) >= 2 and U % 4 == 0 and lam >= 0 and math.gcd(math.prod(ds), n) == 1
    i, j = ev[0], ev[1]
    s = math.isqrt(k + lam * (v - 1))
    assert s * s == k + lam * (v - 1)
    unit = lambda a: [1 if t == a else 0 for t in range(len(ms))]
    us = lambda a: [ds[a] if t == a else 0 for t in range(len(ms))]
    return dict(nid=nid, v=v, k=k, lam=lam, n=n, m=m, ms=ms, ds=ds, c=U // 4, C4=U, t=multiplier(ds, n, p), s=s, s2=2 * m,
                as1=unit(i), as2=unit(j), us1=us(i), us2=us(j))


def check(R, nid):
    g = row_data(R, nid)
    S0 = Search(g["ds"], g["C4"], g["k"], g["lam"], g["t"], g["s"])
    S1 = Search(g["ds"], g["C4"], g["n"], 0, g["t"], g["s2"])
    L0, L1 = leaves(S0), leaves(S1)
    st0, st1 = [0, 0, 0], [0, 0, 0]
    S0.run(S0.root(), st0)
    S1.run(S1.root(), st1)
    VL0 = [vec(g["ds"], g["t"], g["C4"], u) for u in L0]
    VL1 = [vec(g["ds"], g["t"], g["C4"], u) for u in L1]
    ok, ops = klein_join(g["ds"], g["c"], VL0, VL1)
    g.update(L0=L0, L1=L1, VL0=VL0, VL1=VL1, cost0=round(cost(st0, S0.r)), cost1=round(cost(st1, S1.r)),
             killed=ok, ops=ops, S0=S0, S1=S1)
    return g


def list_thm(name, tag, ds, C4, k, lam, t, s, lname, S):
    head = (f"theorem {name}_{tag} :\n    onGrp {ds} (fun v add =>\n      cosetListCheck v add {C4} {k} "
            f"{lean_int(lam)} {t} {s} {lname}) = true")
    st = [0, 0, 0]
    S.run(S.root(), st)
    if cost(st, S.r) <= NODE_CAP:
        return f"{head} := by\n  decide +kernel\n"
    a7rows.NODE_CAP = NODE_CAP
    d, cuts = a7rows.split({"search": S, "nid": name})
    data = f"{ds} {C4} {k} {lean_int(lam)} {t} {s} {lname} {d}"
    out = [f"theorem {name}_{tag}_slice{i} : cosetListSlice {data} {a} {b} =\n    true := by\n  decide +kernel\n"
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
    ds = lean_list(g["ds"])
    C4, c, t = g["C4"], g["c"], g["t"]
    wl = lambda xs: wrap(lean_list(xs), "  ", "    ")
    zv = lambda vec: f"zs{PART[0]} {lean_list([x + 64 for x in vec])}"
    vdefs = "\n".join(f"def {name}V0_{i} : List ℤ :=\n{wrap(zv(v), '  ', '    ')}\n" for i, v in enumerate(g["VL0"]))
    v, add = math.prod(g["ds"]), add_idx(g["ds"])
    T = [[tau * E[add(y, gm)] for y in range(v)] for E in g["VL1"] for gm in range(v) for tau in (1, -1)]
    As = [[a for a in T if all(pair_pt(c, x, y) for x, y in zip(E0, a))] for E0 in g["VL0"]]
    adefs = "\n".join(f"set_option maxHeartbeats 0 in -- large literal lists and kernel decide\ndef {name}A{i} : List (List ℤ) :=\n{wl([zv(a) for a in A])}\n"
                      for i, A in enumerate(As))
    bdefs = "\n".join(
        f"set_option maxHeartbeats 0 in -- large literal lists and kernel decide\ndef {name}B{i} : List (List ℤ × List (List ℤ)) :=\n"
        + wl([f"(zk{PART[0]} {lean_list(list(k))}, {lean_list([zv(x) for x in bk])})" for k, bk in buckets(A).items()])
        + "\n" for i, A in enumerate(As))
    jv = "\n".join(f"theorem {name}_a{i} :\n    onGrp {ds} (fun v add => decide\n      "
                   f"((cands v add {name}VL1).filter (all2 (pairPt {c}) {name}V0_{i}) =\n"
                   f"      {name}A{i})) = true := by\n  decide +kernel\n\n"
                   f"theorem {name}_b{i} : bucketsOK {name}V0_{i} {name}A{i} {name}B{i} = true := by\n"
                   f"  decide +kernel\n\n"
                   + jb_proof(name, i, c, g["VL0"][i], As[i]) +
                   f"\n"
                   f"theorem {name}_jv{i} : joinA {c} {name}V0_{i} {name}A{i} = true :=\n"
                   f"  joinA_of_joinB {name}_b{i} {name}_jb{i}\n"
                   for i in range(len(g["VL0"])))
    chain = "".join(f"    onGrp_kleinJoinV_cons_of {name}_a{i} {name}_jv{i} <|\n" for i in range(len(g["VL0"])))
    doc = (f"{g['nid']}: V = {' × '.join(f'ZMod {d}' for d in g['ds'])}, x ↦ {t}x, c = {c}; "
           f"{len(g['L0'])} contractions (cost {g['cost0']}), {len(g['L1'])} channels (cost {g['cost1']})")
    return f"""{wrap(f"/-- {doc}. -/", "", "", 95)}
def {name}L0 : List (List ℕ) :=
{wl([lean_list(u) for u in g['L0']])}

/-- {g['nid']}'s fixed channels of order 2. -/
def {name}L1 : List (List ℕ) :=
{wl([lean_list(u) for u in g['L1']])}

{list_thm(name, "l0", ds, C4, g['k'], g['lam'], t, g['s'], name + "L0", g['S0'])}
{list_thm(name, "l1", ds, C4, g['n'], 0, t, g['s2'], name + "L1", g['S1'])}
{vdefs}
{adefs}
{bdefs}
def {name}VL0 : List (List ℤ) :=
{wl([f"{name}V0_{i}" for i in range(len(g['VL0']))])}

set_option maxHeartbeats 0 in -- large literal lists and kernel decide
def {name}VL1 : List (List ℤ) :=
{wl([zv(v) for v in g['VL1']])}

theorem {name}_v0 :
    onGrp {ds} (fun v add => decide ({name}L0.map (vecOf v add {t} {C4}) = {name}VL0)) =
      true := by
  decide +kernel

theorem {name}_v1 :
    onGrp {ds} (fun v add => decide ({name}L1.map (vecOf v add {t} {C4}) = {name}VL1)) =
      true := by
  decide +kernel

{jv}
theorem {name}_join :
    onGrp {ds} (fun v add => kleinJoinV v add {c} {name}VL0 {name}VL1) = true :=
{chain}    onGrp_kleinJoinV_nil (by decide)

/-- {g['nid']} has no SDS (the real level on C₂ × C₂ × V). -/
theorem {name}_not_hasSDS (inst : Fintype (Grp {lean_list(g['ms'])})) :
    ¬ @HasSDS (Grp {lean_list(g['ms'])}) _ inst {g['k']} {lean_int(g['lam'])} :=
  not_hasSDS_of_kleinJoinRow (ms := {lean_list(g['ms'])}) (ds := {ds}) (as₁ := {lean_list(g['as1'])})
    (as₂ := {lean_list(g['as2'])}) (us₁ := {lean_list(g['us1'])}) (us₂ := {lean_list(g['us2'])}) (c := {c})
    (k := {g['k']}) (n := {g['n']}) (t := {t}) (s := {g['s']}) (s₂ := {g['s2']})
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) {name}_l0 {name}_l1 {name}_v0 {name}_v1 {name}_join inst
"""


PART = ["00"]


def write(R, part, ids, settle):
    PART[0] = part
    rows = []
    for nid in ids:
        g = check(R, nid)
        if not g["killed"]:
            raise ValueError(f"{nid}: the join has a solution")
        rows.append(g)
        print(nid, len(g["L0"]), g["cost0"], len(g["L1"]), g["cost1"], "ops", g["ops"], flush=True)
    out_dir = ROOT / "lean" / "SignedDifferenceSets" / FOLDER
    out_dir.mkdir(exist_ok=True)
    body = "\n".join(theorem(g) for g in rows)
    intro = wrap(f"{len(rows)} rows ({', '.join(g['nid'] for g in rows)}), each closed by "
                 f"`not_hasSDS_of_kleinJoinRow`: the lists of fixed contractions and fixed channels of order 2 "
                 f"(complete by `cosetListCheck`) admit no choice meeting `fullPt` at every point "
                 f"(generated by `solver/kleinjoinrows.py`).", "", "")
    (out_dir / f"Part{part}.lean").write_text(f"""module

public import SignedDifferenceSets.KleinJoin

/-!
# Rows killed by the real level on C₂ × C₂ × V (G2), part {part}

{intro}
-/

@[expose] public section

namespace SignedDifferenceSets.{FOLDER}

open CosetSearch KleinJoin

set_option maxRecDepth 100000
set_option Elab.async false

/-- Vectors written shifted into ℕ (cheap to elaborate). -/
def zs{part} (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ) - 64

/-- Residue keys written in ℕ. -/
def zk{part} (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ)

{body}
end SignedDifferenceSets.{FOLDER}
""", encoding="utf-8", newline="\n")
    if settle:
        with open(SETTLE, "a", encoding="utf-8", newline="\n") as f:
            for g in rows:
                f.write(f"{g['nid']}\tnone\tG2 real level (R74, R80): contraction and three channels of order 2 on "
                        f"C2 x C2 x V, fixed lists (C10, Tan u = 2) admit no choice; "
                        f"lean/SignedDifferenceSets/{FOLDER}/Part{part}.lean\t"
                        f"SignedDifferenceSets.{FOLDER}.{g['nid'].lower()}_not_hasSDS\n")


def main():
    R = fam_rows()
    if sys.argv[1] == "check":
        for nid in sys.argv[2:]:
            g = check(R, nid)
            print(nid, g["ms"], g["ds"], "t", g["t"], "L0", len(g["L0"]), g["cost0"], "L1", len(g["L1"]), g["cost1"],
                  "ops", g["ops"], "killed", g["killed"], flush=True)
    elif sys.argv[1] == "write":
        ids = [a for a in sys.argv[3:] if not a.startswith("--")]
        write(R, sys.argv[2], ids, "--settle" in sys.argv)


if __name__ == "__main__":
    main()
