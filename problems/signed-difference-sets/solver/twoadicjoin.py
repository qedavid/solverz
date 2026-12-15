"""Angle 2 of the L2 round 2 (R83): channel joins over a rigid 2-group U x Z_r, mirror of
`TwoAdicJoin.lean` and generator of its shape theorems and rows.

Index level as in Lean: U = Grp us numbered in mixed radix (first factor most significant), the
real character table T[psi][u] = Re i^(sum psi_k u_k 4/m_k), channel positions (one per pair
psi, -psi; position 0 the trivial character), tests (coefs over positions, set A, modulus M),
option lists of residue vectors mod N = |U| (patterns d on the <q>-classes of Z_r), and the DFS.

  python solver/twoadicjoin.py count            node counts of every shape
  python solver/twoadicjoin.py shape <name>     Lean data of one shape (stdout)
"""
import itertools
import math
import sys

# (name, us, q, r, cls, e): cls[j] the class of j in Z_r under x -> qx (0 for j = 0),
# e with q^e = 1 mod r and q^e = -1 mod every factor of U.
SHAPES = {
    "q7r3a": ([2, 4], 7, 3),
    "q7r3b": ([2, 2, 2], 7, 3),
    "q11r7a": ([2, 4], 11, 7),
    "q11r7b": ([2, 2, 2], 11, 7),
    "q5r11": ([2, 2], 5, 11),
    "q19r3a": ([4, 4], 19, 3),
    "q19r3b": ([2, 2, 4], 19, 3),
    "q19r3c": ([2, 2, 2, 2], 19, 3),
}


def classes(q, r):
    """cls table (classes 1, 2 = orbits of 1 and of the first j outside it) and exponents."""
    orb1 = []
    x = 1
    while x not in orb1:
        orb1.append(x)
        x = x * q % r
    j2 = next(j for j in range(1, r) if j not in orb1)
    orb2 = []
    x = j2
    while x not in orb2:
        orb2.append(x)
        x = x * q % r
    assert sorted(orb1 + orb2) == list(range(1, r)), (q, r)
    cls = [0] * r
    ex = [0] * r
    for e, j in enumerate(orb1):
        cls[j] = 1
        ex[j] = e
    for e, j in enumerate(orb2):
        cls[j] = 2
        ex[j] = e
    return cls, ex, j2


def mixed(us):
    els = list(itertools.product(*[range(m) for m in us]))
    return els, {u: i for i, u in enumerate(els)}


def table(us):
    els, idx = mixed(us)
    T = []
    for psi in els:
        row = []
        for u in els:
            k = sum(a * b * (4 // m) for a, b, m in zip(psi, u, us)) % 4
            row.append((1, 0, -1, 0)[k])
        T.append(row)
    return T


def neg_of(us):
    els, idx = mixed(us)
    return [idx[tuple((-x) % m for x, m in zip(u, us))] for u in els]


def add_of(us):
    els, idx = mixed(us)
    return lambda a, b: idx[tuple((x + y) % m for x, y, m in zip(els[a], els[b], us))]


def chain_order(us):
    """Characters in an order whose prefixes of size 2^i are subgroups (the refuter's)."""
    els, idx = mixed(us)
    basis = []
    for i, o in enumerate(us):
        if o == 4:
            e = [0] * len(us); e[i] = 2; basis.append(tuple(e))
    for i, o in enumerate(us):
        if o == 2:
            e = [0] * len(us); e[i] = 1; basis.append(tuple(e))
    for i, o in enumerate(us):
        if o == 4:
            e = [0] * len(us); e[i] = 1; basis.append(tuple(e))
    chars = [tuple(0 for _ in us)]
    for b in basis:
        chars = chars + [tuple((x + y) % o for x, y, o in zip(c, b, us)) for c in chars]
    return [idx[c] for c in chars]


def subgroups(us):
    els, idx = mixed(us)
    add = add_of(us)
    N = len(els)
    subs = {frozenset([0])}
    frontier = [frozenset([0])]
    while frontier:
        nxt = []
        for S in frontier:
            for g in range(N):
                if g in S:
                    continue
                T = set(S)
                ch = True
                while ch:
                    ch = False
                    for a in list(T):
                        for b in [g] + list(T):
                            c = add(a, b)
                            if c not in T:
                                T.add(c); ch = True
                T = frozenset(T)
                if T not in subs:
                    subs.add(T); nxt.append(T)
        frontier = nxt
    return sorted((S for S in subs if len(S) > 1), key=lambda S: (len(S), sorted(S)))


def positions(us):
    """Channel positions: reps of {psi, -psi} in chain order; pos_of[psi]."""
    neg = neg_of(us)
    order = []
    pos_of = {}
    for c in chain_order(us):
        if neg[c] in pos_of:
            pos_of[c] = pos_of[neg[c]]
        else:
            pos_of[c] = len(order)
            order.append(c)
    return order, pos_of


def tests(us):
    """Per position p: tests (coefs [(pos, kappa)], A, M) of the subgroups completed at p."""
    els, idx = mixed(us)
    N = len(els)
    T = table(us)
    add = add_of(us)
    neg = neg_of(us)
    order, pos_of = positions(us)
    out = [[] for _ in order]
    for S in subgroups(us):
        last = max(pos_of[c] for c in S)
        perp = [u for u in range(N) if all(T[c][u] == 1 for c in S)]
        seen = set()
        for u in range(N):
            cf = {}
            for c in S:
                if T[c][u] != 0:
                    cf[pos_of[c]] = cf.get(pos_of[c], 0) + T[c][u]
            row = tuple(sorted((p, k) for p, k in cf.items() if k != 0))
            if row in seen:
                continue
            seen.add(row)
            A = sorted(add(u, w) for w in perp)
            # validity (as Lean checks it)
            for i in range(N):
                lhs = 2 * sum(k * T[order[p]][i] for p, k in row)
                rhs = len(S) * ((1 if i in A else 0) + (1 if neg[i] in A else 0))
                assert lhs == rhs, (S, u, i)
            out[last].append((list(row), A, len(S)))
    return order, out


def box_bound(q):
    return math.isqrt(2 * q * q)


def pats(q, r, cls):
    """(x, y) in [-B, B]^2 with sum_j (d j - d (j + h))^2 = 2 q^2 for every h in [1, r)."""
    B = box_bound(q)
    out = []
    for xi in range(2 * B + 1):
        for yi in range(2 * B + 1):
            x, y = xi - B, yi - B
            d = [x if c == 1 else y if c == 2 else 0 for c in cls]
            if all(sum((d[j] - d[(j + h) % r]) ** 2 for j in range(r)) == 2 * q * q
                   for h in range(1, r)):
                out.append((x, y))
    return out


def opts(q, r, N, cls):
    """Channel options (sum q) and W options (r does not divide sum d - q), residues mod N,
    in the order Lean computes them (first occurrence kept)."""
    rinv = pow(r, -1, N)
    C, W = [], []
    for x, y in pats(q, r, cls):
        d = [x if c == 1 else y if c == 2 else 0 for c in cls]
        sd = sum(d)
        if (q - sd) % r == 0:
            a0 = (q - sd) // r
            v = [(a0 + dj) % N for dj in d]
            if v not in C:
                C.append(v)
        else:
            w0 = rinv * (q - sd)
            v = [(w0 + dj) % N for dj in d]
            if v not in W:
                W.append(v)
    return C, W


def run(us, q, r, Wmode="kill", cap=None):
    """DFS; returns (nodes, joins, test evaluations)."""
    N = math.prod(us)
    cls, ex, j2 = classes(q, r)
    C, W = opts(q, r, N, cls)
    order, tst = tests(us)
    if Wmode == "dvd":  # r | b: W options are channel options (sanity)
        W = C
    stats = [0, 0, 0]
    acc = []

    def passes(p):
        for coefs, A, M in tst[p]:
            stats[2] += 1
            for j in range(r):
                if sum(k * acc[pp][j] for pp, k in coefs) % M:
                    return False
        return True

    def go(p):
        if p == len(order):
            stats[1] += 1
            return
        for o in (W if p == 0 else C):
            stats[0] += 1
            acc.append(o)
            if passes(p):
                go(p + 1)
            acc.pop()
    go(0)
    return stats, len(C), len(W), sum(len(t) for t in tst)


# ---------------------------------------------------------------- Lean emit

def ilist(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def wrap(text, indent="    ", width=100):
    """Break a long literal at ', ' so lines stay within the width."""
    out, line = [], indent
    for tok in text.split(", "):
        piece = tok if line.strip() == "" else ", " + tok
        if len(line) + len(piece) > width - 1 and line.strip():
            out.append(line + ",")
            line = indent + tok
        else:
            line += piece
    out.append(line)
    return chr(10).join(out)


def shape_data(name):
    us, q, r = SHAPES[name]
    N = math.prod(us)
    cls, ex, j2 = classes(q, r)
    B = box_bound(q)
    rinv = pow(r, -1, N)
    C, W = opts(q, r, N, cls)
    order, tst = tests(us)
    return dict(us=us, q=q, r=r, N=N, cls=cls, ex=ex, j2=j2, B=B, rinv=rinv, C=C, W=W,
                T=table(us), neg=neg_of(us), ord=order, tests=tst)


def lean_tests(tst):
    levs = []
    for lv in tst:
        ts = []
        for coefs, A, M in lv:
            ts.append("⟨" + "[" + ", ".join("(%d, %d)" % (p, k) for p, k in coefs) + "], "
                      + ilist(A) + ", " + str(M) + "⟩")
        levs.append("[" + ", ".join(ts) + "]")
    return "[" + ", ".join(levs) + "]"


def shape_lean(name):
    d = shape_data(name)
    nm = name
    out = []
    out.append("/-! ### Shape %s: U = %s, q = %d, r = %d -/" % (nm, " × ".join(
        "Z%d" % m for m in d["us"]), d["q"], d["r"]))
    out.append("")
    out.append("/-- The real character table of `Grp %s`. -/" % ilist(d["us"]))
    out.append("def %sT : List (List ℤ) :=" % nm)
    out.append(wrap("[" + ", ".join(ilist(row) for row in d["T"]) + "]", "  "))
    out.append("")
    out.append("/-- The tests of the subgroups of the dual, by channel position. -/")
    out.append("def %sTests : List (List Test) :=" % nm)
    out.append(wrap(lean_tests(d["tests"]), "  "))
    out.append("")
    out.append("/-- Channel options (residues mod %d). -/" % d["N"])
    out.append("def %sC : List (List ℤ) :=" % nm)
    out.append(wrap("[" + ", ".join(ilist(v) for v in d["C"]) + "]", "  "))
    out.append("")
    out.append("/-- Options of the contraction to `ZMod %d` with `%d ∤ b`. -/" % (d["r"], d["r"]))
    out.append("def %sW : List (List ℤ) :=" % nm)
    out.append(wrap("[" + ", ".join(ilist(v) for v in d["W"]) + "]", "  "))
    out.append("")
    P = len(d["ord"])
    out.append("/-- The kernel's checks on `Grp %s` for `q = %d`, `r = %d`. -/" % (
        ilist(d["us"]), d["q"], d["r"]))
    out.append("theorem %sCheck : onGrp %s (fun N add => joinCheck N add %d %d %d %d %d" % (
        nm, ilist(d["us"]), d["r"], d["q"], d["B"], d["rinv"], d["j2"]))
    out.append("    %s %s" % (ilist(d["cls"]), ilist(d["ex"])))
    out.append("    %s" % ilist(d["neg"]))
    out.append("    %s" % ilist(d["ord"]))
    out.append("    %sT %sTests %sC %sW) = true := by" % (nm, nm, nm, nm))
    out.append("  decide +kernel")
    out.append("")
    nW, nC = len(d["W"]), len(d["C"])
    for i in range(nW):
        for j in range(nC):
            out.append("theorem %s_s%d_%d : sliceOK %d (%sW, %sTests.getD 0 []) (%sC, %sTests.getD 1 [])"
                       % (nm, i, j, d["r"], nm, nm, nm, nm))
            out.append("    (restLv %d %sC %sTests) (%sW.getD %d []) (%sC.getD %d []) = true := by"
                       % (P, nm, nm, nm, i, nm, j))
            out.append("  decide +kernel")
            out.append("")
    out.append("/-- No channel join on `Grp %s × ZMod %d` for `q = %d`: the search, slice by slice. -/"
               % (ilist(d["us"]), d["r"], d["q"]))
    out.append("theorem %sDfs : dfs %d [] (levels %d %sC %sW %sTests) = true := by" % (
        nm, d["r"], P, nm, nm, nm))
    out.append("  rw [levels_eq (by norm_num)]")
    out.append("  refine dfs_of_slices (forall_mem_of_getD (d := []) fun a ha =>")
    out.append("    forall_mem_of_getD (d := []) fun b hb => ?_)")
    out.append("  have ha' : a < %d := by simpa [%sW] using ha" % (nW, nm))
    out.append("  have hb' : b < %d := by simpa [%sC] using hb" % (nC, nm))
    out.append("  interval_cases a <;> interval_cases b")
    names = ["%s_s%d_%d" % (nm, i, j) for i in range(nW) for j in range(nC)]
    out.append(wrap("exacts [" + ", ".join(names) + "]", "  "))
    out.append("")
    return chr(10).join(out)


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "count":
        for name, (us, q, r) in SHAPES.items():
            st, nc, nw, nt = run(us, q, r)
            st2, _, _, _ = run(us, q, r, "dvd")
            print(name, us, q, r, "C", nc, "W", nw, "tests", nt, "kill nodes/joins/evals", st,
                  "| r|b joins", st2[1], flush=True)
    elif cmd == "shapes":
        # python solver/twoadicjoin.py shapes <out.lean> <Module> name...
        out, mod, names = sys.argv[2], sys.argv[3], sys.argv[4:]
        head = ["module", "", "public import SignedDifferenceSets.TwoAdicJoin", "", "/-!",
                "# Channel-join shapes: " + ", ".join(names), "",
                "Per shape `(U, q, r)` the data of `TwoAdicJoin.joinCheck` (character table, tests,",
                "option lists) and the search, slice by slice over the first two levels",
                "(`TwoAdicJoin.dfs_of_slices`). Generated by `solver/twoadicjoin.py`.", "-/", "",
                "@[expose] public section", "", "namespace SignedDifferenceSets.TwoAdicJoinRows." + mod,
                "", "open TwoAdicJoin", "", "set_option maxRecDepth 100000", ""]
        body = [shape_lean(n) for n in names]
        tail = ["end SignedDifferenceSets.TwoAdicJoinRows." + mod, ""]
        with open(out, "w", encoding="utf-8", newline=chr(10)) as f:
            f.write(chr(10).join(head + body + tail))
    elif cmd == "shape":
        sys.stdout.reconfigure(encoding="utf-8")
        print(shape_lean(sys.argv[2]))


# ---------------------------------------------------------------- rows

BY_QR = {(7, 3): ["q7r3a", "q7r3b"], (11, 7): ["q11r7a", "q11r7b"], (5, 11): ["q5r11"],
         (19, 3): ["q19r3a", "q19r3b", "q19r3c"]}
SHAPE_MOD = {n: ("ShapesB" if n.startswith("q19") else "ShapesA") for n in SHAPES}


def v2(m):
    a = 0
    while m % 2 == 0:
        m //= 2; a += 1
    return a


def read_rows(path="scratch/ideator/l2c/zrule.out"):
    rows = []
    for line in open(path, encoding="utf-8"):
        if not line.startswith("N"):
            continue
        head, rest = line.split("[", 1)
        grp, tail = rest.split("]", 1)
        f = head.split()
        t = tail.split()
        rows.append(dict(id=f[0], v=int(f[3]), k=int(f[4]), lam=int(f[5]),
                         ms=[int(x) for x in grp.split(",")], q=int(t[1]), r=int(t[2])))
    return rows


def e_of(q, r):
    e = 1
    while not (pow(q, e, r) == 1 and (pow(q, e) + 1) % 4 == 0 or
               (pow(q, e, r) == 1 and q % 4 == 1)):
        e += 1
    return e


def plan(row):
    """Shape, forms and preimages for a row, or None."""
    ms, q, r, k, lam = row["ms"], row["q"], row["r"], row["k"], row["lam"]
    v = math.prod(ms)
    s0 = math.isqrt(k + lam * (v - 1))
    assert s0 * s0 == k + lam * (v - 1)
    ir = next((i for i, m in enumerate(ms) if m % r == 0), None)
    if ir is None:
        return None
    for name in BY_QR[(q, r)]:
        us = SHAPES[name][0]
        N = math.prod(us)
        if math.gcd(N * r, q) != 1:
            continue
        # assign U factors (largest first) to distinct source factors
        avail = sorted(range(len(ms)), key=lambda i: -v2(ms[i]))
        assign = {}
        used = set()
        ok = True
        for j in sorted(range(len(us)), key=lambda j: -us[j]):
            c = next((i for i in avail if i not in used and ms[i] % us[j] == 0), None)
            if c is None:
                ok = False; break
            assign[j] = c; used.add(c)
        if not ok:
            continue
        # signs: for every sigma, eps: N does not divide or r does not divide the quotient
        good = all(not ((sg * s0 - ep * q) % N == 0 and ((sg * s0 - ep * q) // N) % r == 0)
                   for sg in (1, -1) for ep in (1, -1))
        if not good:
            continue
        L = len(ms)
        A = [[1 if i == assign[j] else 0 for i in range(L)] for j in range(len(us))]
        a = [1 if i == ir else 0 for i in range(L)]

        def crt(m, conds):
            return next(x for x in range(m) if all(x % md == res for md, res in conds))
        P = []
        for t in range(len(us)):
            i = assign[t]
            conds = [(us[t], 1)] + ([(r, 0)] if i == ir else [])
            x = [0] * L
            x[i] = crt(ms[i], conds)
            P.append(x)
        x = [0] * L
        conds = [(r, 1)] + [(us[j], 0) for j in range(len(us)) if assign[j] == ir]
        x[ir] = crt(ms[ir], conds)
        return dict(name=name, us=us, s0=s0, A=A, a=a, P=P, p0=x, e=e_of(q, r))
    return None


def fold(text, width=100):
    """Break lines over the width at a space (continuation indented 4)."""
    out = []
    for line in text.split(chr(10)):
        while len(line) > width:
            k = line.rfind(" ", 0, width - 4)
            out.append(line[:k])
            line = "    " + line[k + 1:]
        out.append(line)
    return chr(10).join(out)


def grp_type(ms):
    return " × ".join("ZMod %d" % m for m in ms)


def row_lean(row, pl):
    nm = pl["name"]
    out = []
    out.append("/-! ### %s: no (%d, %d, %d) SDS in %s -/" % (row["id"], row["v"], row["k"],
                                                           row["lam"], grp_type(row["ms"])))
    out.append("")
    out.append("namespace %s" % row["id"])
    out.append("")
    out.append("/-- %s: the contraction onto `Grp %s × ZMod %d` admits no channel join (shape `%s`). -/"
               % (row["id"], ilist(pl["us"]), row["r"], nm))
    out.append("theorem not_hasSDS : ¬ HasSDS (%s) %d %d :=" % (grp_type(row["ms"]), row["k"],
                                                              row["lam"]))
    out.append("  not_hasSDS_of_row (ms := %s) (us := %s) (r := %d) (q := %d) (e := %d) (s0 := %d)"
               % (ilist(row["ms"]), ilist(pl["us"]), row["r"], row["q"], pl["e"], pl["s0"]))
    out.append(wrap("(A := [" + ", ".join(ilist(x) for x in pl["A"]) + "]) (a := " + ilist(pl["a"])
                    + ") (P := [" + ", ".join(ilist(x) for x in pl["P"]) + "]) (p0 := "
                    + ilist(pl["p0"]) + ")", "    "))
    out.append("    (by decide) (by decide) (by decide +kernel) (by decide +kernel)")
    out.append("    %s.%sCheck %s.%sDfs _" % (SHAPE_MOD[nm], nm, SHAPE_MOD[nm], nm))
    out.append("")
    out.append("end %s" % row["id"])
    out.append("")
    return chr(10).join(out)


def part_lean(part, rows):
    ids = [r["id"] for r, _ in rows]
    mods = sorted({SHAPE_MOD[p["name"]] for _, p in rows})
    head = ["module", ""] + ["public import SignedDifferenceSets.TwoAdicJoinRows.%s" % m for m in mods] + [
        "", "/-!", "# Channel-join rows (L2 round 2, Angle 2), part %s" % part, "",
        wrap(", ".join(ids) + ".", ""), "",
        "Each row: a quotient `Grp ms →+ Grp us × ZMod r` (forms `A`, `a`, onto by the preimages",
        "`P`, `p0`), the row's arithmetic (`JoinRow`: q prime, q² = k − λ, the signs) and its shape's",
        "join (`TwoAdicJoin.not_hasSDS_of_row`). Generated by `solver/twoadicjoin.py`.", "-/", "",
        "@[expose] public section", "",
        "namespace SignedDifferenceSets.TwoAdicJoinRows.%s" % part, "", "open TwoAdicJoin", ""]
    body = [row_lean(r, p) for r, p in rows]
    return chr(10).join(head + body + ["end SignedDifferenceSets.TwoAdicJoinRows.%s" % part, ""])


def rows_main(outdir, per=12):
    rows = read_rows()
    planned, missing = [], []
    for r in rows:
        p = plan(r)
        (planned if p else missing).append((r, p))
    print("planned", len(planned), "missing", [r["id"] for r, _ in missing])
    parts = []
    for i in range(0, len(planned), per):
        name = "Part%02d" % (i // per + 1)
        with open("%s/%s.lean" % (outdir, name), "w", encoding="utf-8", newline=chr(10)) as f:
            f.write(fold(part_lean(name, planned[i:i + per])))
        parts.append((name, [r["id"] for r, _ in planned[i:i + per]]))
    for name, ids in parts:
        print(name, " ".join(ids))
    for r, p in planned:
        print(r["id"], p["name"], r["ms"], p["us"], "e", p["e"], "s0", p["s0"])


if __name__ == "__main__" and sys.argv[1] == "rows":
    rows_main(sys.argv[2])
