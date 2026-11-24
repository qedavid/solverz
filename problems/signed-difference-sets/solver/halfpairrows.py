"""Rows killed by the halved join (G2 angle 4, R91), written as Lean:
`lean/SignedDifferenceSets/HalvedJoinRows/Part<nn>.lean`.

`halfpairrows.py <part> <id> ...`: for each row (from `scratch/w19/fam/families.tsv`) the halving
certificate (`halvingrows.row_cert`: ZMod (2r) x V, p with m^2 = p^e), the form eps on the factor
of order 2 outside the quotient and its unit vector u (eps u = 1, u in ker psi), the lists of
p-fixed halved contractions (sum s/2) and halved twists (sum m) by `joinrows.leaves`, their vectors
and the join `halfJoinV` (|Z1| + |Z2| <= c pointwise for no pair and shift).
`halfpairrows.py check <id> ...`: counts only.
`halfpairrows.py quad <part> <id> ...`: |K| = 4 (two factors of order 2 outside the quotient): the four-vector
join `kleinJoinV` on the doubled vectors, `HalfQuadCert` (`HalvedQuad.lean`), parts `HalvedQuadRows/`. Standard library only; Lean rechecks everything.
"""
import math
import sys
from pathlib import Path

import halvingrows as hv
from a7rows import Search, cost, lean_list, wrap
from joinrows import add_idx, leaves, vec
from marows import lst

CAP = 8_000  # node equivalents per declaration (as halvingrows)
ROOT = Path(__file__).resolve().parent.parent
OUTDIR = ROOT / "lean" / "SignedDifferenceSets" / "HalvedJoinRows"


def row_data(nid):
    v, k, lam, ms = hv.rows()[nid]
    d = hv.row_cert(v, k, lam, ms)
    m = math.isqrt((k - lam) // 4)
    assert 4 * m * m == k - lam and m * m == d["p"] ** d["e"]
    half = k // 2
    K2 = half if (half - m) % 2 == 0 else half - 1
    # the factor of order 2 that psi kills: psi reads factors through A's unit rows
    src = {row.index(1) for row in d["A"]}
    js = [t for t, x in enumerate(ms) if x == 2 and t not in src]
    units = [[1 if t == j else 0 for t in range(len(ms))] for j in js]
    as_ = units[0]
    ds = [d["r"]] + d["ks"]
    S1 = hv.search(d)
    S2 = Search(ds, d["c"], K2, 0, d["p"], m)
    S2.QN, S2.T, S2.k = m * m, 0, K2
    S2.root = lambda: (0, sum(z for _, z in S2.cls), [], 0, 0, 0, K2)
    L1, L2 = leaves(S1), leaves(S2)
    V1 = [vec(ds, d["p"], d["c"], u) for u in L1]
    V2 = [vec(ds, d["p"], d["c"], u) for u in L2]
    return dict(nid=nid, v=v, k=k, lam=lam, ms=ms, d=d, m=m, K2=K2, as_=as_, us=as_, ds=ds, units=units,
                S1=S1, S2=S2, L1=L1, L2=L2, V1=V1, V2=V2)


def joined(g):
    """Pairs (E1, E2, shift) meeting the box (0 for a kill)."""
    n, add, c = math.prod(g["ds"]), add_idx(g["ds"]), g["d"]["c"]
    return sum(1 for a in g["V1"] for b in g["V2"] for s in range(n)
               if all(abs(a[y]) + abs(b[add(y, s)]) <= c for y in range(n)))


def split(S):
    """`halvingrows.split` for a list search (its survivors are listed, so no `run` assert)."""
    st = [0, 0, 0]
    S.run(S.root(), st)
    total = cost(st, S.r)
    if total <= CAP:
        return total, 0, None
    for dep in range(1, S.r + 1):
        costs = []
        for nd in S.frontier(S.root(), dep):
            st = [0, 0, 0]
            S.run(nd, st)
            costs.append(cost(st, S.r))
        if max(costs, default=0) > CAP:
            continue
        cuts, acc = [0], 0.0
        for i, cst in enumerate(costs):
            if acc + cst > CAP and i > cuts[-1]:
                cuts.append(i)
                acc = 0.0
            acc += cst
        cuts.append(len(costs))
        return total, dep, cuts
    raise ValueError("no depth splits it")


def list_proof(name, tag, head, S, args, targs):
    """`{name}_{tag}`: one `decide +kernel`, or `halfList_of_slices` over the frontier."""
    total, dep, cuts = split(S)
    if cuts is None:
        return f"set_option maxRecDepth 100000 in\ntheorem {name}_{tag} : {head} := by decide +kernel\n"
    out = [f"set_option maxRecDepth 100000 in\ntheorem {name}_{tag}_top : halfTop {targs} {dep} {cuts[-1]} = true := by\n"
           f"  decide +kernel\n"]
    for i, (a, b) in enumerate(zip(cuts, cuts[1:])):
        out.append(f"set_option maxRecDepth 100000 in\ntheorem {name}_{tag}_slice{i} :\n"
                   f"    halfListSlice {args} {dep} {a} {b} = true := by\n  decide +kernel\n")
    chain = "".join(f"    .cons {name}_{tag}_slice{i} <|\n" for i in range(len(cuts) - 1))
    out.append(f"/-- Cost {round(total)} in {len(cuts) - 1} slices at depth {dep}. -/\n"
               f"theorem {name}_{tag} : {head} :=\n"
               f"  halfList_of_slices (d := {dep})\n{wrap(lean_list(cuts[1:]), '    ', '      ')}\n"
               f"    {name}_{tag}_top <|\n{chain}    .single\n")
    return "\n".join(out)


JOIN_SPLIT = 8  # halved twists above which the join goes one twist per declaration


def quad_join(g, V1, V2):
    """`{name}_join` for the four-vector join, `KleinJoinRows`' layout: per halved contraction E0 its
    filtered candidates `A`, buckets by residues mod 4, `joinB` in chunks (`kleinjoinrows.jb_proof`)."""
    import kleinjoinrows as kj
    name, c, nl = g["nid"].lower(), g["d"]["c"], chr(10)
    C = c // 2
    ds = lst(g["ds"])
    v, add = math.prod(g["ds"]), add_idx(g["ds"])
    T = [[tau * E[add(y, gm)] for y in range(v)] for E in V2 for gm in range(v) for tau in (1, -1)]
    wl = lambda xs: wrap(lean_list(xs), "  ", "    ")
    out = []
    for i, E0 in enumerate(V1):
        A = [a for a in T if all(kj.pair_pt(C, x, y) for x, y in zip(E0, a))]
        Bk = kj.buckets(A)
        out.append(f"def {name}V0_{i} : List ℤ :={nl}{wl(E0)}{nl}")
        out.append(f"set_option maxHeartbeats 0 in{nl}-- elaborating the long list literal exceeds the default{nl}def {name}A{i} : List (List ℤ) :={nl}"
                   f"{wl([lean_list(a) for a in A])}{nl}")
        out.append(f"set_option maxHeartbeats 0 in{nl}-- elaborating the long list literal exceeds the default{nl}def {name}B{i} : List (List ℤ × List (List ℤ)) :={nl}"
                   + wl([f"({lean_list(list(k))}, {lean_list([lean_list(x) for x in bk])})" for k, bk in Bk.items()])
                   + nl)
        out.append(f"theorem {name}_a{i} :{nl}    onGrp {ds} (fun v add => decide{nl}      "
                   f"((cands v add {name}VL2).filter (all2 (pairPt {C}) {name}V0_{i}) ={nl}"
                   f"      {name}A{i})) = true := by{nl}  decide +kernel{nl}")
        out.append(f"theorem {name}_b{i} : bucketsOK {name}V0_{i} {name}A{i} {name}B{i} = true := by{nl}"
                   f"  decide +kernel{nl}")
        out.append(kj.jb_proof(name, i, C, E0, A))
        out.append(f"theorem {name}_jv{i} : joinA {C} {name}V0_{i} {name}A{i} = true :={nl}"
                   f"  joinA_of_joinB {name}_b{i} {name}_jb{i}{nl}")
    out.append(f"theorem {name}_vl1 : {name}VL1 ={nl}{wrap(lean_list([f'{name}V0_{i}' for i in range(len(V1))]), '    ', '      ')} :={nl}  rfl{nl}")
    chain = "".join(f"    onGrp_kleinJoinV_cons_of {name}_a{i} {name}_jv{i} <|{nl}" for i in range(len(V1)))
    out.append(f"theorem {name}_join : {name}Cert.join {c} {name}VL1 {name}VL2 = true := by{nl}"
               f"  rw [{name}_vl1]{nl}  exact{nl}{chain}    onGrp_kleinJoinV_nil (by decide){nl}")
    return nl.join(out)


def join_proof(g, quad=False):
    """`{name}_v1`, `{name}_v2` (the vectors as data) and `{name}_join`: one `decide +kernel`, or
    `join_cons` over the split list (halved twists for a pair, halved contractions for a quad)."""
    name, c, nl = g["nid"].lower(), g["d"]["c"], chr(10)
    cert = "HalfQuadCert" if quad else "HalfPairCert"
    k = 2 if quad else 1
    V1 = [[k * x for x in v] for v in g["V1"]]
    V2 = [[k * x for x in v] for v in g["V2"]]
    out = [f"def {name}VL1 : List (List ℤ) :={nl}{wrap(lean_list([lean_list(v) for v in V1]), '  ', '    ')}{nl}",
           f"def {name}VL2 : List (List ℤ) :={nl}{wrap(lean_list([lean_list(v) for v in V2]), '  ', '    ')}{nl}",
           f"theorem {name}_v1 : {name}Cert.vecs {c} {name}L1 {name}VL1 = true := by{nl}  decide +kernel{nl}",
           f"theorem {name}_v2 : {name}Cert.vecs {c} {name}L2 {name}VL2 = true := by{nl}  decide +kernel{nl}"]
    if quad:
        out.append(quad_join(g, V1, V2))
        return nl.join(out)
    split = V2
    if len(split) <= JOIN_SPLIT and not quad:
        out.append(f"theorem {name}_join : {name}Cert.join {c} {name}VL1 {name}VL2 = true := by{nl}  decide +kernel{nl}")
        return nl.join(out)
    for e, v in enumerate(split):
        vec = wrap(lean_list([lean_list(v)]), '    ', '      ')
        args = f"{nl}{vec} {name}VL2" if quad else f" {name}VL1{nl}{vec}"
        out.append(f"theorem {name}_join{e} : {name}Cert.join {c}{args} = true := by{nl}  decide +kernel{nl}")
    nil = f"[] {name}VL2" if quad else f"{name}VL1 []"
    out.append(f"theorem {name}_join_nil : {name}Cert.join {c} {nil} = true := by decide +kernel{nl}")
    chain = "".join(f"  {cert}.join_cons {name}_join{e} <|{nl}" for e in range(len(split)))
    out.append(f"theorem {name}_join : {name}Cert.join {c} {name}VL1 {name}VL2 = true :={nl}{chain}  {name}_join_nil{nl}")
    return nl.join(out)


def block(g, quad=False):
    d, name, nid = g["d"], g["nid"].lower(), g["nid"]
    ds, c, p = lst(g["ds"]), d["c"], d["p"]
    s2, m, K2 = d["s"] // 2, g["m"], g["K2"]
    l1 = wrap(lean_list([lean_list(u) for u in g["L1"]]), "  ", "    ")
    l2 = wrap(lean_list([lean_list(u) for u in g["L2"]]), "  ", "    ")
    p1 = list_proof(name, "l1", f"{name}Cert.list₁ {name}Row {name}L1 = true", g["S1"],
                    f"{ds} {c} {d['Q']} {d['t']} {d['K']} {p} {s2} {name}L1",
                    f"{ds} {c} {d['Q']} {d['K']} {p} {s2}")
    p2 = list_proof(name, "l2", f"{name}Cert.list₂ {c} {name}L2 = true", g["S2"],
                    f"{ds} {c} {m * m} 0 {K2} {p} {m} {name}L2", f"{ds} {c} {m * m} {K2} {p} {m}")
    return f"""/-- {nid} SDS({g['v']},{g['k']},{g['lam']},{lst(g['ms'])}): `L = ZMod {d['r']} × Grp {lst(d['ks'])}`,
`c = {c}`, `x ↦ {p}x`, `m = {m}`; {len(g['L1'])} halved contractions, {len(g['L2'])} halved twists. -/
def {name}Row : Row := ⟨{nid[1:]}, {lst(g['ms'])}, {g['k']}, {g['lam']}⟩

/-- {nid}'s certificate. -/
def {name}Cert : HalfPairCert :=
  ⟨⟨⟨{d['r']}, {d['i']}, {d['s']}, {d['K']}, {lst(d['ks'])}, {lst([lst(a) for a in d['A']])},
    {lst([lst(q) for q in d['P']])}⟩, {p}, {d['e']}⟩, {lst(g['as_'])}, {lst(g['us'])}, {m}, {K2}⟩

theorem {name}_ok : {name}Cert.Ok {name}Row := by decide +kernel

/-- {nid}'s `p`-fixed halved contractions. -/
def {name}L1 : List (List ℕ) :=
{l1}

/-- {nid}'s `p`-fixed halved twists. -/
def {name}L2 : List (List ℕ) :=
{l2}

{p1}
{p2}
{join_proof(g, quad)}
/-- {nid} has no SDS (the halved join). -/
theorem {name}_not_hasSDS (inst : Fintype (Grp {lst(g['ms'])})) :
    ¬ @HasSDS (Grp {lst(g['ms'])}) _ inst {g['k']} {g['lam']} :=
  HalfPairCert.not_hasSDS (w := {name}Row) (h := {name}Cert) {name}_ok {name}_l1 {name}_l2
    {name}_v1 {name}_v2 {name}_join inst
"""


def quad_joined(g):
    """Choices (E0, three signed translates) meeting fullPt on the doubled vectors (0 for a kill)."""
    n, add, C = math.prod(g["ds"]), add_idx(g["ds"]), g["d"]["c"] // 2
    cands = [[t * b[add(y, s)] for y in range(n)] for b in g["V2"] for s in range(n) for t in (1, -1)]
    pair = lambda a, b: all(abs(x + y) <= 2 * C and abs(x - y) <= 2 * C for x, y in zip(a, b))
    hits = 0
    for a in g["V1"]:
        A = [x for x in cands if pair(a, x)]
        for x in A:
            for y in A:
                if not pair(x, y):
                    continue
                for z in A:
                    if pair(x, z) and pair(y, z) and all(
                            (a[i] + e1 * x[i] + e2 * y[i] + e1 * e2 * z[i]) % 2 == 0
                            and abs(a[i] + e1 * x[i] + e2 * y[i] + e1 * e2 * z[i]) <= 2 * C
                            for i in range(n) for e1 in (1, -1) for e2 in (1, -1)):
                        hits += 1
    return hits


def quad_block(g):
    b = block(g, quad=True)
    u1, u2 = g["units"]
    b = b.replace(f"def {g['nid'].lower()}Cert : HalfPairCert :=", f"def {g['nid'].lower()}Cert : HalfQuadCert :=")
    old = f"{lst(g['as_'])}, {lst(g['us'])}, {g['m']}, {g['K2']}⟩"
    assert old in b
    b = b.replace(old, f"{lst(u1)}, {lst(u2)},\n    {lst(u1)}, {lst(u2)}, {g['m']}, {g['K2']}⟩")
    b = b.replace("HalfPairCert.not_hasSDS", "HalfQuadCert.not_hasSDS").replace("(the halved join)", "(the four-vector halved join)")
    return b


def main():
    if sys.argv[1] == "quad":
        part, ids = sys.argv[2], sys.argv[3:]
        gs = [row_data(nid) for nid in ids]
        for g in gs:
            assert len(g["units"]) == 2 and quad_joined(g) == 0, g["nid"]
        out = OUTDIR.parent / "HalvedQuadRows"
        out.mkdir(exist_ok=True)
        (out / f"Part{part}.lean").write_text(f"""module

public import SignedDifferenceSets.HalvedQuad

/-!
# Rows killed by the four-vector halved join (G2 angle 4, R91), part {part}

{len(ids)} rows ({', '.join(ids)}), each closed by `HalfQuadCert.not_hasSDS`: no `p`-fixed halved
contraction and three halved twists (complete lists by `halfListCheck`) meet `fullPt` on their
doubled vectors at every point (generated by `solver/halfpairrows.py quad`).
-/

@[expose] public section

namespace SignedDifferenceSets.HalvedQuadRows

open Halving HalvedJoin CosetSearch KleinJoin

set_option maxRecDepth 100000
set_option Elab.async false

{chr(10).join(quad_block(g) for g in gs)}
end SignedDifferenceSets.HalvedQuadRows
""", encoding="utf-8", newline=chr(10))
        return
    if sys.argv[1] == "check":
        for nid in sys.argv[2:]:
            g = row_data(nid)
            st1, st2 = [0, 0, 0], [0, 0, 0]
            g["S1"].run(g["S1"].root(), st1)
            g["S2"].run(g["S2"].root(), st2)
            print(nid, g["ds"], "|L1|", len(g["L1"]), round(cost(st1, g["S1"].r)), "|L2|", len(g["L2"]),
                  round(cost(st2, g["S2"].r)), "pairs", joined(g))
        return
    part, ids = sys.argv[1], sys.argv[2:]
    gs = [row_data(nid) for nid in ids]
    for g in gs:
        assert joined(g) == 0, g["nid"]
    OUTDIR.mkdir(exist_ok=True)
    (OUTDIR / f"Part{part}.lean").write_text(f"""module

public import SignedDifferenceSets.HalvedJoin

/-!
# Rows killed by the halved join (G2 angle 4, R91), part {part}

{len(ids)} rows ({', '.join(ids)}), each closed by `HalfPairCert.not_hasSDS`: no `p`-fixed halved
contraction and halved twist (complete lists by `halfListCheck`) meet `|Z¹| + |Zᵏ| ≤ c` at every
point for any relative shift (generated by `solver/halfpairrows.py`).
-/

@[expose] public section

namespace SignedDifferenceSets.HalvedJoinRows

open Halving HalvedJoin CosetSearch

set_option Elab.async false

{chr(10).join(block(g) for g in gs)}
end SignedDifferenceSets.HalvedJoinRows
""", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
