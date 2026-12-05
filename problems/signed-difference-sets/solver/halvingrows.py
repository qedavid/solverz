"""Rows killed by halving (G2 angle 1, R80), written as Lean: `lean/SignedDifferenceSets/HalvingRows/Part<nn>.lean`.

`halvingrows.py <part> <id> ...`: for each row (from `scratch/w19/fam/families.tsv`) the C28 certificate on the top
cyclic quotient ZMod (2r) x V (`evenrows.cert`, r = exp U / 2) plus the prime p with Q - t = p^e, and the search
`HalvingCert.search` by one `decide +kernel`. Appends settle lines to `scratch/w19/settle-g2b.tsv` only with --settle.
Standard library only.
"""
import json
import math
import sys
from pathlib import Path

from evenrows import cert
from marows import lst
from a7rows import Search, cost

NL = chr(10)
CAP = 8_000  # node equivalents per declaration (~1.7 ms, ~0.15 MB each)

ROOT = Path(__file__).resolve().parent.parent
FAM = ROOT / "scratch" / "w19" / "fam" / "families.tsv"
OUTDIR = ROOT / "lean" / "SignedDifferenceSets" / "HalvingRows"
SETTLE = ROOT / "scratch" / "w19" / "settle-g2b.tsv"


def rows():
    out = {}
    with open(FAM, encoding="utf-8") as f:
        head = f.readline().rstrip("\n").split("\t")
        for line in f:
            r = dict(zip(head, line.rstrip("\n").split("\t")))
            out[r["id"]] = (int(r["v"]), int(r["k"]), int(r["lam"]), json.loads(r["group"]))
    return out


def row_cert(v, k, lam, ms):
    two = [m & -m for m in ms]
    odd = math.prod(m // (m & -m) for m in ms)
    e2 = max(two)
    r = e2 // 2
    c = v // (e2 * odd)
    lf = ([r] if r > 1 else []) + ([odd] if odd > 1 else [])
    ce = cert(ms, k, lam, lf, c)
    assert ce, (ms, lf, c)
    rr, i, s, K, ks, A, P = ce
    assert rr == r
    Q, t = (k + lam * (2 * c - 1)) // 4, lam * c // 2
    n1 = Q - t
    p = min(d for d in range(2, n1 + 1) if n1 % d == 0)
    e = round(math.log(n1, p))
    assert p ** e == n1 and math.gcd(p, r * math.prod(ks)) == 1
    return dict(r=r, i=i, s=s, K=K, ks=ks, A=A, P=P, c=c, Q=Q, t=t, p=p, e=e)


def search(d):
    S = Search([d["r"]] + d["ks"], d["c"], d["K"], 0, d["p"], d["s"] // 2)
    S.QN, S.T, S.k = d["Q"], d["t"], d["K"]
    S.root = lambda: (0, sum(z for _, z in S.cls), [], 0, 0, 0, d["K"])
    return S


def split(S):
    """(total cost, depth, cuts) with each slice of the frontier at most CAP; depth 0: one check."""
    st = [0, 0, 0]
    assert S.run(S.root(), st)
    total = cost(st, S.r)
    if total <= CAP:
        return total, 0, None
    for dep in range(1, S.r + 1):
        nodes = S.frontier(S.root(), dep)
        costs = []
        for nd in nodes:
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
        cuts.append(len(nodes))
        return total, dep, cuts
    raise ValueError("no depth splits it")


def search_proof(low, d, total, dep, cuts):
    if cuts is None:
        return f"""set_option maxRecDepth 100000 in
theorem {low}_search : {low}Cert.search {low}Row = true := by decide +kernel
"""
    args = f"{lst([d['r']] + d['ks'])} {d['c']} {d['Q']} {d['t']} {d['K']} {d['p']} {d['s'] // 2} {dep}"
    targs = f"{lst([d['r']] + d['ks'])} {d['c']} {d['Q']} {d['K']} {d['p']} {d['s'] // 2} {dep}"
    out = [f"""set_option maxRecDepth 100000 in
theorem {low}_top : halfTop {targs} {cuts[-1]} = true := by decide +kernel
"""]
    for j, (a, b) in enumerate(zip(cuts, cuts[1:])):
        out.append(f"""set_option maxRecDepth 100000 in
theorem {low}_slice{j} : halfSlice {args} {a} {b} = true := by
  decide +kernel
""")
    n = len(cuts) - 1
    cl = [f"{x}," for x in cuts[1:-1]] + [f"{cuts[-1]}]"]
    cl[0] = "[" + cl[0]
    lines, line = [], "  halfSearch_of_slices"
    for tok in cl + [f"{low}_top <|"]:
        if len(line) + len(tok) + 1 > 98:
            lines.append(line)
            line = "    " + tok
        else:
            line += " " + tok
    lines.append(line)
    lines += [f"    .cons {low}_slice{j} <|" for j in range(n)] + ["    .single"]
    out.append(f"""/-- {low}'s search: cost {round(total)} in {n} slices at depth {dep}. -/
theorem {low}_search : {low}Cert.search {low}Row = true :=
""" + NL.join(lines) + NL)
    return NL.join(out)


def main():
    part, ids = sys.argv[1], [a for a in sys.argv[2:] if not a.startswith("--")]
    R = rows()
    blocks, settle = [], []
    for nid in ids:
        v, k, lam, ms = R[nid]
        d = row_cert(v, k, lam, ms)
        low = nid.lower()
        blocks.append(f"""/-- {nid} SDS({v},{k},{lam},{lst(ms)}): `L = ZMod {d['r']} × Grp {lst(d['ks'])}`, `c = {d['c']}`,
`Q = {d['Q']}`, `t = {d['t']}`, `Q − t = {d['p']}^{d['e']}`, `K = {d['K']}`, `Σ Z = ±{d['s'] // 2}`. -/
def {low}Row : Row := ⟨{nid[1:]}, {lst(ms)}, {k}, {lam}⟩

/-- {nid}'s certificate. -/
def {low}Cert : HalvingCert :=
  ⟨⟨{d['r']}, {d['i']}, {d['s']}, {d['K']}, {lst(d['ks'])}, {lst([lst(a) for a in d['A']])},
    {lst([lst(q) for q in d['P']])}⟩, {d['p']}, {d['e']}⟩

theorem {low}_ok : {low}Cert.Ok {low}Row := by decide +kernel

{search_proof(low, d, *split(search(d)))}
/-- {nid} has no SDS (halving). -/
theorem {low}_not_hasSDS (inst : Fintype (Grp {lst(ms)})) :
    ¬ @HasSDS (Grp {lst(ms)}) _ inst {k} {lam} :=
  HalvingCert.not_hasSDS (w := {low}Row) (h := {low}Cert) {low}_ok {low}_search inst
""")
        settle.append(f"{nid}\tnone\tG2 angle 1 (R80): halving on ZMod {2 * d['r']} x V, the halved contraction on "
                      f"ZMod {d['r']} x Grp {lst(d['ks'])} fixed by x -> {d['p']}x (C9, Q - t = {d['p']}^{d['e']}) is "
                      f"empty; lean/SignedDifferenceSets/HalvingRows/Part{part}.lean\t"
                      f"SignedDifferenceSets.HalvingRows.{low}_not_hasSDS")
    OUTDIR.mkdir(exist_ok=True)
    body = "\n".join(blocks)
    (OUTDIR / f"Part{part}.lean").write_text(f"""module

public import SignedDifferenceSets.Halving

/-!
# Rows killed by halving (G2 angle 1, R80), part {part}

{len(ids)} rows ({', '.join(ids)}),
each closed by `HalvingCert.not_hasSDS`: the halved contraction one level below
the top cyclic quotient, fixed by `x ↦ p x`, has no candidate
(generated by `solver/halvingrows.py`).
-/

@[expose] public section

namespace SignedDifferenceSets.HalvingRows

open Halving CosetSearch

set_option Elab.async false

{body}
end SignedDifferenceSets.HalvingRows
""", encoding="utf-8", newline="\n")
    if "--settle" in sys.argv:
        with open(SETTLE, "a", encoding="utf-8", newline="\n") as f:
            f.write("".join(s + "\n" for s in settle))


if __name__ == "__main__":
    main()
