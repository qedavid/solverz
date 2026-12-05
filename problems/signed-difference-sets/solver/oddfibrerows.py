"""Rows with U = C2 closed by lifted lists (R93: the odd-fibre split on Z2 x V, Angle 1 of the G4/G5
ideator), written as Lean under `lean/SignedDifferenceSets/OddFibreRows/`.

The channel X of order 2 (and the contraction P) on V = Grp ds, fixed by a generator t of the
multipliers, is listed completely by `QuotLift`: lists of its coset sums on two quotients Grp q1,
Grp q2 (`quotListCheck`), then the search `go` on V with those coset sums prescribed (`liftAll`).

`oddfibrerows.py check <id> [q1 q2]`: list sizes and node counts (q as 3x3, 1x21, 19, ...).
`oddfibrerows.py notwist <part> <id>:<q1>:<q2> ...`: rows with no channel at all
(`not_hasSDS_of_noTwistRow`).
`oddfibrerows.py join <part> <id>:<q1>:<q2> ...`: rows whose lists do not join
(`not_hasSDS_of_liftJoinRow`).
Standard library only; Lean rechecks everything.
"""
import csv
import re
import math
import sys
from pathlib import Path

import a7rows
import joinrows
from a7rows import Search, cycles, digits, insertion_sort, lean_int, lean_list, number, wrap

sys.setrecursionlimit(100000)
ROOT = Path(__file__).resolve().parent.parent
OUTDIR = ROOT / "lean" / "SignedDifferenceSets" / "OddFibreRows"


def qidx(ds, q):
    """`LiftSearch.qIdx ds q` on the numbers."""
    return lambda y: number([a % d for a, d in zip(digits(y, ds), q)], q)


def quot_list(q, t, c, Q, T, K, s):
    """`quotListCheck`'s survivors on Grp q and its node count."""
    S = Search(q, c, K, 0, t, s)
    S.QN, S.T, S.k = Q, T, K
    S.root = lambda: (0, sum(z for _, z in S.cls), [], 0, 0, 0, K)
    L = joinrows.leaves(S)
    st = [0, 0, 0]
    S.run(S.root(), st)
    return L, st[0], S


class Lift:
    """`QuotLift.go` on Grp ds, node for node."""

    def __init__(self, ds, t, C, Q, T, parts):
        self.ds, self.t, self.C, self.Q, self.T = ds, t, C, Q, T
        v = math.prod(ds)
        self.v = v
        lab, roots, cls = cycles(ds, t)
        self.cls = insertion_sort(cls)
        self.lab = lab
        self.ms = []
        for r, _ in self.cls:
            self.ms.append([[sum(1 for y in range(v) if lab[y] == r and qn(y) == k) for k in range(vq)]
                            for qn, vq in parts])
        self.parts = parts
        for (r, z), m in zip(self.cls, self.ms):
            assert all(sum(mi) == z for mi in m)
        self.add = lambda a, b: number([(x + y) % d for x, y, d in zip(digits(a, ds), digits(b, ds), ds)], ds)

    def init(self, Ys):
        out = []
        for i, (qn, vq) in enumerate(self.parts):
            out.append([(Ys[i][k], sum(m[i][k] for m in self.ms)) for k in range(vq)])
        return out

    def need(self, cells):
        big, tot = self.Q + 1, 0
        for d, u in cells:
            tot += (0 if d == 0 else big) if u == 0 else (d * d + u - 1) // u
        return tot

    def children(self, node):
        """`lFrontier`'s children of a node (i, pre, sq, P), in order."""
        i, pre, sq, P = node
        C, Q = self.C, self.Q
        z, ms = self.cls[i][1], self.ms[i]
        out = []
        for u in range(2 * C + 1):
            x = u - C
            sq2 = sq + z * x * x
            if sq2 > Q:
                out.append(None)
                continue
            P2 = [[(d - m * x, w - m) for (d, w), m in zip(cells, mi)] for cells, mi in zip(P, ms)]
            if any(self.need(cells) > Q - sq2 for cells in P2):
                out.append(None)
                continue
            out.append((i + 1, pre + [u], sq2, P2))
        return out

    def run_node(self, node, stats, found):
        """`go` from a node: stats = [nodes, tries]; leaves that pass go to `found`."""
        C, Q, v = self.C, self.Q, self.v
        i, pre, sq, P = node
        stats[0] += 1
        if i == len(self.cls):
            if sq != Q:
                return
            val = {r: u - C for (r, _), u in zip(self.cls, pre)}
            f = [val[self.lab[y]] for y in range(v)]
            for g in range(1, v):
                if sum(f[y] * f[self.add(y, g)] for y in range(v)) != self.T:
                    return
            found.append(list(pre))
            return
        for ch in self.children(node):
            stats[1] += 1
            if ch is not None:
                self.run_node(ch, stats, found)

    def root(self, Ys):
        return (0, [], 0, self.init(Ys))

    def frontier(self, node, d):
        if d == 0 or node[0] == len(self.cls):
            return [node]
        return [n for ch in self.children(node) if ch is not None for n in self.frontier(ch, d - 1)]

    def run(self, Ys, stats, found):
        self.run_node(self.root(Ys), stats, found)


def parse_q(text):
    return [int(x) for x in text.split("x")]


def lift_lists(ds, t, C, Q, T, K, s, q1, q2):
    """Quotient lists, their vectors, and the lifted list with node counts."""
    out = {}
    v = math.prod(ds)
    qs = []
    for q in (q1, q2):
        c = v // math.prod(q)
        L, nodes, S = quot_list(q, t, C * c, Q + T * (c - 1), T * c, K, s)
        V = [joinrows.vec(q, t, C * c, u) for u in L]
        qs.append(dict(q=q, c=c, L=L, V=V, nodes=nodes, S=S))
    lift = Lift(ds, t, C, Q, T, [(qidx(ds, q["q"]), math.prod(q["q"])) for q in qs])
    stats, found = [0, 0], []
    for Y1 in qs[0]["V"]:
        for Y2 in qs[1]["V"]:
            lift.run([Y1, Y2], stats, found)
    out.update(qs=qs, L=sorted(found), nodes=stats[0], tries=stats[1], lift=lift)
    return out


def row(table, nid):
    g = joinrows.row_data(table, nid)
    g["r"] = g.pop("s2")
    return g


def lst(xs):
    return lean_list(xs)


def grp(ms):
    return " × ".join(f"ZMod {m}" for m in ms)


CAP = 1500  # tries per declaration (~0.6 MB each on top of ~2.6 GB)
NL = chr(10)


def pair_proof(lift, head, args_top, args_slice, Ys, pname):
    """`{pname}`: one pair of targets, by one `decide +kernel` or by slices of the frontier."""
    root = lift.root(Ys)
    st = [0, 0]
    lift.run_node(root, st, [])
    if st[0] + st[1] <= CAP:
        return f"theorem {pname} :{NL}    {head} := by{NL}  decide +kernel{NL}", st
    for dep in range(1, len(lift.cls) + 1):
        nodes = lift.frontier(root, dep)
        costs = []
        for nd in nodes:
            c = [0, 0]
            lift.run_node(nd, c, [])
            costs.append(c[0] + c[1])
        if max(costs, default=0) > CAP:
            continue
        cuts, acc = [0], 0
        for i, c in enumerate(costs):
            if acc + c > CAP and i > cuts[-1]:
                cuts.append(i)
                acc = 0
            acc += c
        cuts.append(len(nodes))
        break
    out = [f"theorem {pname}_top :{NL}{wrap(f'liftTop {args_top} {dep} {cuts[-1]} = true := by', '    ', '      ')}"
           f"{NL}  decide +kernel{NL}"]
    for i, (x, y) in enumerate(zip(cuts, cuts[1:])):
        out.append(f"theorem {pname}_s{i} :{NL}"
                   f"{wrap(f'liftSlice {args_slice} {dep} {x} {y} = true := by', '    ', '      ')}{NL}"
                   f"  decide +kernel{NL}")
    chain = "".join(f"    .cons {pname}_s{i} <|{NL}" for i in range(len(cuts) - 1))
    out.append(f"theorem {pname} :{NL}    {head} :={NL}  liftCheck_of_slices (d := {dep}){NL}"
               f"{wrap(lst(cuts[1:]), '    ', '      ')}{NL}    {pname}_top <|{NL}{chain}    .single{NL}")
    return NL.join(out), st


QCAP = 8000  # node equivalents per quotient-search declaration (as halfpairrows)


def quot_proof(qname, q, C, Q, T, K, t, s, Lname):
    """`{qname}`: `quotListCheck` on Grp q, by one `decide +kernel` or by slices; `None` when one
    `decide +kernel` at the use site suffices."""
    S = q["S"]
    st = [0, 0, 0]
    S.run(S.root(), st)
    if a7rows.cost(st, S.r) <= QCAP:
        return None
    c = q["c"]
    qs = lst(q["q"])
    cc, QQ, TT = f"({C} * {c})", f"({lean_int(Q)} + {lean_int(T)} * (({c} : ℤ) - 1))", f"({lean_int(T)} * {c})"
    for dep in range(1, S.r + 1):
        nodes = S.frontier(S.root(), dep)
        costs = []
        for nd in nodes:
            c2 = [0, 0, 0]
            S.run(nd, c2)
            costs.append(a7rows.cost(c2, S.r))
        if max(costs, default=0) > QCAP:
            continue
        cuts, acc = [0], 0.0
        for i, cst in enumerate(costs):
            if acc + cst > QCAP and i > cuts[-1]:
                cuts.append(i)
                acc = 0.0
            acc += cst
        cuts.append(len(nodes))
        break
    out = [f"theorem {qname}_top :{NL}"
           f"{wrap(f'quotTop {qs} {cc} {QQ} {lean_int(K)} {t} {lean_int(s)} {dep} {cuts[-1]} = true := by', '    ', '      ')}"
           f"{NL}  decide +kernel{NL}"]
    for i, (x, y) in enumerate(zip(cuts, cuts[1:])):
        out.append(f"theorem {qname}_s{i} :{NL}"
                   f"{wrap(f'quotSlice {qs} {cc} {QQ} {TT} {lean_int(K)} {t} {lean_int(s)} {Lname} {dep} {x} {y} = true := by', '    ', '      ')}"
                   f"{NL}  decide +kernel{NL}")
    chain = "".join(f"    .cons {qname}_s{i} <|{NL}" for i in range(len(cuts) - 1))
    head = wrap(f"onGrp {qs} (fun v add => quotListCheck v add {cc} {QQ} {TT} {lean_int(K)} {t} {lean_int(s)} "
                f"{Lname}) = true", "    ", "      ")
    out.append(f"theorem {qname} :{NL}{head} :={NL}  quotList_of_slices (d := {dep}){NL}"
               f"{wrap(lst(cuts[1:]), '    ', '      ')}{NL}    {qname}_top <|{NL}{chain}    .single{NL}")
    return NL.join(out)


def hall_text(groups):
    """The `liftAll` proof from the pair theorems, grouped by first target, with `<|` chains."""
    out = []
    for names in groups:
        inner = "".join(f"onGrp_liftAll_cons₂ {nm} <|\n        " for nm in names)
        out.append(f"    onGrp_liftAll_cons\n      ({inner}onGrp_liftAll_nil₂ (by decide)) <|\n")
    return "".join(out) + "    onGrp_liftAll_nil (by decide)\n"


def fix_halls(text):
    """Rewrites every nested `liftAll` proof of a generated part into `hall_text`'s form."""
    lines = text.split("\n")
    out, i = [], 0
    while i < len(lines):
        out.append(lines[i])
        if lines[i].strip().startswith("(by decide +kernel)") and lines[i].endswith("<|") and \
                i + 1 < len(lines) and "onGrp_liftAll" in lines[i + 1]:
            j = i + 1
            block = []
            while j < len(lines) and lines[j].strip():
                block.append(lines[j])
                j += 1
            names = re.findall(r"onGrp_liftAll_cons₂ (\S+) <\|", "\n".join(block))
            groups = {}
            for nm in names:
                key = re.search(r"_p(\d+)_\d+$", nm).group(1)
                groups.setdefault(int(key), []).append(nm)
            out.append(hall_text([groups[k] for k in sorted(groups)]).rstrip("\n"))
            i = j
            continue
        i += 1
    return "\n".join(out)


def complete_thm(name, ds, C, Q, T, K, t, s, Lname, res):
    """`{name}`: `ListComplete` on Grp ds from the two quotient lists."""
    q1, q2 = res["qs"]
    thm, name = name, name.replace("_complete", "")
    dsl = lst(ds)
    hds = f"(Grp.fintype {dsl} (by decide)) (Grp.indexed {dsl} (by decide))"
    defs = []
    for j, q in enumerate(res["qs"], 1):
        defs.append(f"/-- {name}: the coset-sum entries on `Grp {lst(q['q'])}` ({q['nodes']} nodes). -/{NL}"
                    f"def {name}Q{j} : List (List ℕ) :={NL}{wrap(lst([lst(u) for u in q['L']]), '  ', '    ')}{NL}")
        for i, Y in enumerate(q["V"]):
            defs.append(f"def {name}Y{j}_{i} : List ℤ :={NL}{wrap(lst(Y), '  ', '    ')}{NL}")
        defs.append(f"/-- {name}: their vectors. -/{NL}"
                    f"def {name}V{j} : List (List ℤ) :={NL}"
                    f"{wrap(lst([f'{name}Y{j}_{i}' for i in range(len(q['V']))]), '  ', '    ')}{NL}")
    lift = res["lift"]
    qps = [quot_proof(f"{name}_q{j}", q, C, Q, T, K, t, s, f"{name}Q{j}") for j, q in enumerate(res["qs"], 1)]
    hL = [f"{name}_q{j}" if qp else "(by decide +kernel)" for j, qp in enumerate(qps, 1)]
    qa, qb = lst(q1["q"]), lst(q2["q"])
    parts = f"[(LiftSearch.qIdx {dsl} {qa}, {qa}.prod),{NL}        (LiftSearch.qIdx {dsl} {qb}, {qb}.prod)]"
    proofs, total = [], [0, 0]
    for i, Y1 in enumerate(q1["V"]):
        for j, Y2 in enumerate(q2["V"]):
            y1, y2 = f"{name}Y1_{i}", f"{name}Y2_{j}"
            head = (f"onGrp {dsl} (fun v add => liftListCheck v add {t} {C} {lean_int(Q)} {lean_int(T)}{NL}"
                    f"      {parts}{NL}      [{y1}, {y2}] {Lname}) = true")
            pr, st = pair_proof(lift, head, f"{dsl} {t} {C} {lean_int(Q)} {qa} {qb} {y1} {y2}",
                                f"{dsl} {t} {C} {lean_int(Q)} {lean_int(T)} {qa} {qb} {y1} {y2} {Lname}",
                                [Y1, Y2], f"{name}_p{i}_{j}")
            proofs.append(pr)
            total[0] += st[0]
            total[1] += st[1]
    n1, n2 = len(q1["V"]), len(q2["V"])

    hall = hall_text([[f"{name}_p{i}_{j}" for j in range(n2)] for i in range(n1)]).rstrip(NL)
    return NL.join(defs) + NL + "".join(qp + NL for qp in qps if qp) + NL.join(proofs) + f"""
/-- {name}: the lifted search, {total[0]} nodes, {total[1]} tries. -/
theorem {thm} :
    @ListComplete (Grp {dsl}) _
      {hds}
      {C} {lean_int(Q)} {lean_int(T)} {lean_int(K)} {t} {lean_int(s)} {Lname} :=
  listComplete_grp (q₁ := {qa}) (q₂ := {qb}) (c₁ := {q1['c']}) (c₂ := {q2['c']})
    (L₁ := {name}Q1) (L₂ := {name}Q2) (V₁ := {name}V1) (V₂ := {name}V2) _
    (by decide) (by decide) rfl rfl (by decide) {hL[0]} (by decide +kernel)
    {hL[1]} (by decide +kernel) <|
{hall}
"""


def header(part, rows, kind):
    return f"""module

public import SignedDifferenceSets.OddFibre

/-!
# Rows with U = C₂ closed by lifted lists, part {part}

{wrap(f"{len(rows)} rows ({', '.join(rows)}): {kind} (R93, Angle 1; generated by `solver/oddfibrerows.py`).", "", "")}
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

"""


def notwist_block(g, q1, q2):
    name = g["nid"].lower()
    res = lift_lists(g["ds"], g["t"], 2, g["n"], 0, g["n"], g["r"], q1, q2)
    assert res["L"] == [], (g["nid"], len(res["L"]))
    print(g["nid"], "Q", [len(q["L"]) for q in res["qs"]], [q["nodes"] for q in res["qs"]], "lift", res["nodes"],
          flush=True)
    ds = lst(g["ds"])
    return complete_thm(f"{name}Lx_complete", g["ds"], 2, g["n"], 0, g["n"], g["t"], g["r"], "[]", res) + f"""
/-- {g['nid']} SDS({g['v']},{g['k']},{g['lam']},{lst(g['ms'])}): no channel of order 2 on `Grp {ds}`
fixed by `x ↦ {g['t']}x`. -/
theorem {name}_not_hasSDS : ¬ HasSDS ({grp(g['ms'])}) {g['k']} {lean_int(g['lam'])} :=
  not_hasSDS_of_noTwistRow (ms := {lst(g['ms'])}) (ds := {ds}) (as := {lst(g['as_'])})
    (us := {lst(g['us'])}) (k := {g['k']}) (n := {g['n']}) (t := {g['t']}) (r := {g['r']})
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) {name}Lx_complete _
"""


LX_DONE = {}  # (ds, n, r, t) -> (Lx name, Lx, VLx) emitted earlier in this part


def join_block(g, q1, q2):
    name = g["nid"].lower()
    ds, t, k = g["ds"], g["t"], g["k"]
    dsl = lst(ds)
    key = (tuple(ds), g["n"], g["r"], t)
    out = []
    rc = lift_lists(ds, t, 2, k + g["lam"], 2 * g["lam"], k, g["s"], q1, q2)
    Lc = rc["L"]
    VLc = [joinrows.vec(ds, t, 2, u) for u in Lc]
    if key in LX_DONE:
        xname, Lx, VLx = LX_DONE[key]
        xnodes = "shared"
    else:
        rx = lift_lists(ds, t, 2, g["n"], 0, g["n"], g["r"], q1, q2)
        Lx = rx["L"]
        VLx = [joinrows.vec(ds, t, 2, u) for u in Lx]
        xname = name
        LX_DONE[key] = (xname, Lx, VLx)
        xnodes = rx["nodes"]
        out.append(f"/-- {g['nid']}: the `t`-fixed channels of order 2 (sum `r = {g['r']}`). -/{NL}"
                   f"def {name}Lx : List (List ℕ) :={NL}{wrap(lst([lst(u) for u in Lx]), '  ', '    ')}{NL}")
        out.append(complete_thm(f"{name}Px_complete", ds, 2, g["n"], 0, g["n"], t, g["r"], f"{name}Lx", rx))
        out.append(f"def {name}VLx : List (List ℤ) :={NL}{wrap(lst([lst(u) for u in VLx]), '  ', '    ')}{NL}")
    assert joinrows.join1(ds, k, VLc, VLx), (g["nid"], "the lists join")
    print(g["nid"], "Lc", len(Lc), rc["nodes"], "Lx", len(Lx), xnodes, flush=True)
    out.append(f"/-- {g['nid']}: the `t`-fixed contractions (sum `s = {g['s']}`). -/{NL}"
               f"def {name}Lc : List (List ℕ) :={NL}{wrap(lst([lst(u) for u in Lc]), '  ', '    ')}{NL}")
    out.append(complete_thm(f"{name}Pc_complete", ds, 2, k + g["lam"], 2 * g["lam"], k, t, g["s"],
                            f"{name}Lc", rc))
    for i, u in enumerate(VLc):
        out.append(f"def {name}VLc{i} : List ℤ :={NL}{wrap(lst(u), '  ', '    ')}{NL}")
    out.append(f"def {name}VLc : List (List ℤ) :={NL}"
               f"{wrap(lst([f'{name}VLc{i}' for i in range(len(VLc))]), '  ', '    ')}{NL}")
    for i in range(len(VLc)):
        out.append(f"theorem {name}_jv{i} :{NL}    onGrp {dsl} (fun v add => join1V v add {k} [{name}VLc{i}] "
                   f"{xname}VLx) = true := by{NL}  decide +kernel{NL}")
    chain = "".join(f"    onGrp_join1V_cons {name}_jv{i} <|{NL}" for i in range(len(VLc)))
    out.append(f"theorem {name}_join :{NL}    onGrp {dsl} (fun v add => join1 v add {t} 2 {k} {name}Lc "
               f"{xname}Lx) = true :={NL}"
               f"  onGrp_join1_of_vecs (VLc := {name}VLc) (VLx := {xname}VLx) (by decide +kernel){NL}"
               f"    (by decide +kernel) <|{NL}{chain}    onGrp_join1V_nil (by decide){NL}")
    out.append(f"""/-- {g['nid']} SDS({g['v']},{g['k']},{g['lam']},{lst(g['ms'])}): no `t`-fixed contraction and
channel of order 2 on `Grp {dsl}` (`x ↦ {t}x`) join. -/
theorem {name}_not_hasSDS : ¬ HasSDS ({grp(g['ms'])}) {g['k']} {lean_int(g['lam'])} :=
  not_hasSDS_of_liftJoinRow (ms := {lst(g['ms'])}) (ds := {dsl}) (as := {lst(g['as_'])})
    (us := {lst(g['us'])}) (k := {k}) (n := {g['n']}) (t := {t}) (s := {g['s']}) (r := {g['r']})
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) {name}Pc_complete
    {xname}Px_complete {name}_join _
""")
    return NL.join(out)


def row_any(table, nid):
    """`row` without the `open` check (controls: rows with a known set)."""
    r = dict(table[nid])
    st = r["status"]
    r["status"] = "open"
    g = joinrows.row_data({nid: r}, nid)
    g["r"] = g.pop("s2")
    g["status"] = st
    return g


def test_block(g, q1, q2):
    """A control: the lifted lists of a row with a known set join (`join1 = false`), and dropping
    an entry of the channel list breaks its completeness check (`liftAll = false`)."""
    name = "t" + g["nid"].lower()
    ds, t, k = g["ds"], g["t"], g["k"]
    dsl = lst(ds)
    rc = lift_lists(ds, t, 2, k + g["lam"], 2 * g["lam"], k, g["s"], q1, q2)
    rx = lift_lists(ds, t, 2, g["n"], 0, g["n"], g["r"], q1, q2)
    Lc, Lx = rc["L"], rx["L"]
    VLc = [joinrows.vec(ds, t, 2, u) for u in Lc]
    VLx = [joinrows.vec(ds, t, 2, u) for u in Lx]
    assert Lx and not joinrows.join1(ds, k, VLc, VLx), (g["nid"], "control does not join")
    print(g["nid"], "Lc", len(Lc), "Lx", len(Lx), flush=True)
    out = [f"/-- {g['nid']} ({g['status']}): the `t`-fixed channels of order 2. -/{NL}"
           f"def {name}Lx : List (List ℕ) :={NL}{wrap(lst([lst(u) for u in Lx]), '  ', '    ')}{NL}",
           complete_thm(f"{name}Px_complete", ds, 2, g["n"], 0, g["n"], t, g["r"], f"{name}Lx", rx),
           f"/-- {g['nid']}: the `t`-fixed contractions. -/{NL}"
           f"def {name}Lc : List (List ℕ) :={NL}{wrap(lst([lst(u) for u in Lc]), '  ', '    ')}{NL}",
           complete_thm(f"{name}Pc_complete", ds, 2, k + g["lam"], 2 * g["lam"], k, t, g["s"],
                        f"{name}Lc", rc)]
    q1d, q2d = rx["qs"]
    qa, qb = lst(q1d["q"]), lst(q2d["q"])
    out.append(f"""/-- {g['nid']} has a set: its lists join, so `not_hasSDS_of_liftJoinRow` cannot apply. -/
theorem {name}_joins :
    onGrp {dsl} (fun v add => join1 v add {t} 2 {k} {name}Lc {name}Lx) = false := by
  decide +kernel

/-- A broken certificate is refused: without its first entry the channel list fails the lifted
search. -/
theorem {name}_broken :
    onGrp {dsl} (fun v add => liftAll v add {t} 2 {g['n']} 0
      (LiftSearch.qIdx {dsl} {qa}, {qa}.prod) (LiftSearch.qIdx {dsl} {qb}, {qb}.prod)
      {name}Px_completeV1 {name}Px_completeV2 {name}Lx.tail) = false := by
  decide +kernel
""".replace("_completeV", "V"))
    return NL.join(out)


def write_test(specs):
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    blocks, ids = [], []
    for spec in specs:
        nid, a, b = spec.split(":")
        blocks.append(test_block(row_any(table, nid), parse_q(a), parse_q(b)))
        ids.append(nid)
    path = ROOT / "lean" / "SignedDifferenceSets" / "Tests" / "OddFibre.lean"
    path.write_text(f"""module

public import SignedDifferenceSets.OddFibre

/-!
# Tests for the lifted lists of the odd-fibre split (R93)

Controls {', '.join(ids)} (rows with a known set): the lifted lists of `t`-fixed contractions and
channels of order 2 are complete (`ListComplete`, as for the rows) and they join (`join1 = false`),
so the row theorem does not kill them; the channel list without its first entry fails the lifted
search (a broken certificate is refused). Generated by `solver/oddfibrerows.py test`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.OddFibreTests

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

{NL.join(blocks)}
end SignedDifferenceSets.Tests.OddFibreTests
""", encoding="utf-8", newline="\n")
    print("wrote", path)


def write(part, specs, kind, block):
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    blocks, ids = [], []
    for spec in specs:
        nid, a, b = spec.split(":")
        blocks.append(block(row(table, nid), parse_q(a), parse_q(b)))
        ids.append(nid)
    OUTDIR.mkdir(exist_ok=True)
    path = OUTDIR / f"Part{part}.lean"
    path.write_text(header(part, ids, kind) + "\n".join(blocks) + "\nend SignedDifferenceSets.OddFibreRows\n",
                    encoding="utf-8", newline="\n")
    print("wrote", path)


def main():
    table = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    if sys.argv[1] == "check":
        g = row(table, sys.argv[2])
        q1, q2 = parse_q(sys.argv[3]), parse_q(sys.argv[4])
        for what, (C, Q, T, K, s) in [("X", (2, g["n"], 0, g["n"], g["r"])),
                                      ("P", (2, g["k"] + g["lam"], 2 * g["lam"], g["k"], g["s"]))]:
            if what == "P" and len(sys.argv) < 6:
                continue
            res = lift_lists(g["ds"], g["t"], C, Q, T, K, s, q1, q2)
            print(g["nid"], what, "Q", [len(q["L"]) for q in res["qs"]], [q["nodes"] for q in res["qs"]],
                  "lift", res["nodes"], res["tries"], "found", len(res["L"]), flush=True)
    elif sys.argv[1] == "notwist":
        write(sys.argv[2], sys.argv[3:], "no channel of order 2 (`not_hasSDS_of_noTwistRow`)", notwist_block)
    elif sys.argv[1] == "test":
        write_test(sys.argv[2:])
    elif sys.argv[1] == "join":
        write(sys.argv[2], sys.argv[3:], "the contraction and channel lists do not join "
              "(`not_hasSDS_of_liftJoinRow`)", join_block)


if __name__ == "__main__":
    main()
