"""Split rows for rule F2 (OrbitImageSplit.lean): one chained search over several declarations.

`frontier` mirrors `OrbitImage.front` (a step: a level's start, one class's value, a leaf handing
its image to the next level) and counts the search nodes under each frontier node (the measure of
`l1brows.chain_check`); `cuts` packs consecutive frontier nodes into slices of at most `budget`
nodes. The Lean check decides every slice again.
Usage: python l1bsplit.py plan <id> <budget> | gen <out dir> <part> <budget> <id> ...
       | settle <part> <out> <id> ...
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l1brows as L  # noqa: E402

sys.setrecursionlimit(10000)


class Chain:
    def __init__(self, v, k, lam, ms, t, dss):
        self.labG = L.cycles(v, lambda i: L.mulidx(ms, i, t))
        self.s = math.isqrt(k + lam * (v - 1))
        self.k, self.lam = k, lam
        self.levels, dp = [], [1] * len(ms)
        for ds in dss:
            self.levels.append(L.Level(v, k, lam, ms, t, ds, dp, self.labG))
            dp = ds

    def children(self, node):
        """The children of a node as `front` steps to them, and whether it is a search node."""
        if node[0] == "start":
            _, i, Z = node
            if i == len(self.levels):
                return None  # a survivor of the last level: the check fails
            lv = self.levels[i]
            return [("mid", i, Z, 0, lv.NH, 0, 0, frozenset([0]), ())]
        _, i, Z, j, rem, su, sq, acc, vals = node
        lv = self.levels[i]
        C, k, s = lv.c, lv.k, lv.s
        QN = lv.n + lv.lam * C
        T = lv.lam * C
        if j == len(lv.cls):
            if su == s and sq == QN and k in acc:
                vd = dict(vals)
                Y = [vd[lv.labH[h]] for h in range(lv.NH)]
                if all(sum(Y[h] * Y[sh[h]] for h in range(lv.NH)) == T for sh in lv.shifts):
                    return [("start", i + 1, tuple(Y))]
            return []
        r, z, rows, chks = lv.cls[j]
        R = rem - z
        out = []
        for y in sorted(rows):
            su2, sq2 = su + z * y, sq + z * y * y
            if sq2 > QN or abs(s - su2) > C * R:
                continue
            e = s - su2
            if e * e > R * (QN - sq2):
                continue
            acc2 = frozenset(a + z * w for a in acc for w in rows[y] if k - C * R <= a + z * w <= k)
            if not acc2:
                continue
            vd = dict(vals)
            vd[r] = y
            if all(sum(m * vd[q] for q, m in cf) == Z[hp] for hp, cf in chks):
                out.append(("mid", i, Z, j + 1, R, su2, sq2, acc2, tuple(vd.items())))
        return out

    def count(self, node):
        """Search nodes (`go` calls) under a node; raises if a survivor is reached."""
        ch = self.children(node)
        if ch is None:
            raise ValueError("chain does not kill")
        n = 1 if node[0] == "mid" else 0
        return n + sum(self.count(c) for c in ch)

    def frontier(self, d):
        """Costs of `front d` from the row's start, in order."""
        out = []

        def go(node, d):
            if d == 0:
                out.append(self.count(node))
                return
            ch = self.children(node)
            if ch is None:
                raise ValueError("chain does not kill")
            for c in ch:
                go(c, d - 1)
        go(("start", 0, (self.s,)), d)
        return out


def cuts_of(costs, budget):
    cuts, cur = [], 0
    for i, c in enumerate(costs):
        if cur and cur + c > budget:
            cuts.append(i)
            cur = 0
        cur += c
    cuts.append(len(costs))
    return cuts


def plan(v, k, lam, ms, t, dss, budget, maxd=60):
    """Depth, frontier costs and cuts: the shallowest depth whose nodes all fit the budget."""
    ch = Chain(v, k, lam, ms, t, dss)
    for d in range(1, maxd):
        costs = ch.frontier(d)
        if max(costs, default=0) <= budget / 2 or (costs and max(costs) <= budget and d > 30):
            return d, costs, cuts_of(costs, budget)
    costs = ch.frontier(maxd)
    return maxd, costs, cuts_of(costs, budget)


def row_info(rid):
    inst = L.load_rows()
    v, k, lam, ms = L.parse(inst[rid]["key"])
    tsvs = [os.path.join(L.WT, "scratch", "w19", "l1b", f"chain_0{i}.tsv") for i in range(3)]
    ch = L.load_chains(tsvs)
    ms2, t, dss, _ = ch[rid]
    assert ms2 == ms
    return v, k, lam, ms, t, dss


def lit(x):
    return f"({x})" if x < 0 else str(x)


def slice_lean(rid, v, k, lam, ms, t, dss, d, cuts, idx):
    s = math.isqrt(k + lam * (v - 1))
    dl = "[" + ", ".join(L.lean_list(x) for x in dss) + "]"
    args = f"{L.lean_list(ms)} {k} {lit(lam)} {s} {t} {dl} {d}"
    bounds = list(zip([0] + cuts[:-1], cuts))
    out = []
    for i in idx:
        a, b = bounds[i]
        out += [f"theorem {rid}.slice{i} : f2Slice {args} {a} {b} = true := by",
                "  decide +kernel", ""]
    return "\n".join(wrap(ln) for ln in out)


def row_lean(rid, v, k, lam, ms, t, dss, d, cuts, with_slices=True):
    s = math.isqrt(k + lam * (v - 1))
    n = k - lam
    qs = L.primes_of(n)
    fs = L.exps(t, qs, math.lcm(*ms))
    dl = "[" + ", ".join(L.lean_list(x) for x in dss) + "]"
    args = f"{L.lean_list(ms)} {k} {lit(lam)} {s} {t} {dl} {d}"
    out = []
    if with_slices:
        for i, (a, b) in enumerate(zip([0] + cuts[:-1], cuts)):
            out += [f"theorem {rid}.slice{i} : f2Slice {args} {a} {b} = true := by",
                    "  decide +kernel", ""]
    chain = ".single"
    for i in reversed(range(len(cuts))):
        chain = f"(.cons {rid}.slice{i} {chain})" if i else f".cons {rid}.slice{i} {chain}"
    cl = L.lean_list(cuts)
    out += [f"/-- {rid}: no ({v}, {k}, {lam}) SDS in `{L.zname(ms)}`. -/",
            f"theorem {rid}.not_hasSDS : ¬ HasSDS ({L.zname(ms)}) {k} {lit(lam)} :=",
            f"  not_hasSDS_of_f2Row (ms := {L.lean_list(ms)}) (s := {s}) (qs := {L.lean_list(qs)})"
            f" (t := {t})",
            f"    (fs := {L.lean_list(fs)}) (dss := {dl}) (by decide +kernel)",
            f"    (f2Check_of_slices (d := {d}) {cl}",
            "      (by decide +kernel)",
            f"      ({chain})) _", ""]
    return "\n".join(wrap(ln) for ln in out)


def wrap(ln):
    """Breaks a line over 100 characters at spaces (continuation indented 4 more)."""
    if len(ln) <= 100:
        return ln
    ind0 = len(ln) - len(ln.lstrip())
    words, lines, cur = ln.lstrip().split(" "), [], " " * ind0
    for w in words:
        if cur.strip() and len(cur) + 1 + len(w) > 100:
            lines.append(cur)
            cur = " " * (ind0 + 4) + w
        else:
            cur = (cur + " " + w) if cur.strip() else cur + w
    lines.append(cur)
    return "\n".join(lines)


def part_lean(part, rows, imports=None, body=None, what=None):
    ids = ", ".join(r[0] for r in rows)
    imps = ["public import SignedDifferenceSets.OrbitImageSplit"] + [
        f"public import SignedDifferenceSets.OrbitImageRows.{m}" for m in imports or []]
    head = ["module", ""] + imps + ["", "/-!",
            f"# Rule F2 rows (orbit fibres on an enumerated image), {part}", "", ids + ".", "",
            *(what or ["Each row: the chained search split by frontier node (`f2Slice`, one",
                       "declaration each, checked one at a time), joined by `f2Check_of_slices`;",
                       "`OrbitImage.not_hasSDS_of_f2Row`."]),
            "Generated by `solver/l1bsplit.py`.", "-/", "",
            "@[expose] public section", "",
            f"namespace SignedDifferenceSets.OrbitImageRows.{part}", "", "open OrbitImage", "",
            "-- one kernel check at a time: memory grows with a slice's search",
            "set_option Elab.async false", ""]
    return "\n".join(head + (body if body is not None else rows_body(rows)) +
                     [f"end SignedDifferenceSets.OrbitImageRows.{part}", ""])


def rows_body(rows):
    return [row_lean(*r) for r in rows]


def auto_budget(v, budget):
    """`budget`, or for 0 the nodes per slice for a module of about 6-8 GB (measured: v 405 at
    1728 nodes 7.1-7.5 GB, at 2469 8.1-8.3 GB, at 4000 8.4 GB; v 279 at 2508 6.0 GB; v 135 at
    5000 5.5 GB; v 165 at 5000 and v 351 at 2849 killed)."""
    return budget or min(4000, 850000 // v)


def gen(outdir, part, budget, ids):
    rows, rep = [], []
    for rid in ids:
        v, k, lam, ms, t, dss = row_info(rid)
        d, costs, cuts = plan(v, k, lam, ms, t, dss, auto_budget(v, budget))
        rows.append((rid, v, k, lam, ms, t, dss, d, cuts))
        sl = [sum(costs[a:b]) for a, b in zip([0] + cuts[:-1], cuts)]
        rep.append(f"{rid}\td={d}\tfront={len(costs)}\ttotal={sum(costs)}\tslices={len(cuts)}"
                   f"\tmax={max(sl)}\tbudget={auto_budget(v, budget)}")
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, part + ".lean"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(part_lean(part, rows))
    print("\n".join(rep))


def genm(outdir, part, budget, rid):
    """One row over several modules: `<part>s<j>` hold slices of about 20 min each (estimated
    20000 / v nodes per second), `<part>` imports them and closes the row."""
    v, k, lam, ms, t, dss = row_info(rid)
    bud = auto_budget(v, budget)
    d, costs, cuts = plan(v, k, lam, ms, t, dss, bud)
    r = (rid, v, k, lam, ms, t, dss, d, cuts)
    sl = [sum(costs[a:b]) for a, b in zip([0] + cuts[:-1], cuts)]
    cap = 24 * 10 ** 6 // v
    groups, cur, tot = [], [], 0
    for i, c in enumerate(sl):
        if cur and tot + c > cap:
            groups.append(cur)
            cur, tot = [], 0
        cur.append(i)
        tot += c
    groups.append(cur)
    os.makedirs(outdir, exist_ok=True)
    mods = []
    for j, g in enumerate(groups):
        m = f"{part}s{j}"
        mods.append(m)
        txt = part_lean(part, [r], body=[slice_lean(*r, g)], what=[
            f"Slices {g[0]}–{g[-1]} of {rid}'s split search (`f2Slice`), checked one at a time;",
            f"`{part}` joins them."])
        with open(os.path.join(outdir, m + ".lean"), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(txt.replace(f"), {part}\n", f"), {m}\n", 1))
    txt = part_lean(part, [r], imports=mods, body=[row_lean(*r, with_slices=False)], what=[
        "The row from its slices (modules " + ", ".join(f"`{m}`" for m in mods) + "),",
        "joined by `f2Check_of_slices`; `OrbitImage.not_hasSDS_of_f2Row`."])
    with open(os.path.join(outdir, part + ".lean"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    print(f"{rid}\td={d}\tfront={len(costs)}\ttotal={sum(costs)}\tslices={len(cuts)}"
          f"\tmax={max(sl)}\tbudget={bud}\tmods={len(mods)}")
    print("MODS: " + " ".join(mods))


if __name__ == "__main__":
    if sys.argv[1] == "genm":
        genm(sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5])
    elif sys.argv[1] == "plan":
        v, k, lam, ms, t, dss = row_info(sys.argv[2])
        d, costs, cuts = plan(v, k, lam, ms, t, dss, int(sys.argv[3]))
        print(sys.argv[2], "d", d, "front", len(costs), "total", sum(costs), "cuts", len(cuts),
              "max node", max(costs))
    elif sys.argv[1] == "gen":
        gen(sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5:])
    elif sys.argv[1] == "settle":
        L.settle(sys.argv[2], sys.argv[4:], sys.argv[3])
