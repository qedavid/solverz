"""Lean rows for the order-8 join on a Z4 x Z2 x V quotient (G2 round 3, R87 Angles 2-3): the contraction X0 and the
three real channels on V (C10 lists, as Klein3) and the two order-4 channels as Delta_i = F_i(. + 2v) - F_i on
Z_M, M = 4v (Tan u = 4, C82 classes and orbits as ChannelPowSearch, leaf: autocorrelation fails or the vector is
listed), must meet the coset sums of Phi = (eps, phi1) : G -> Z2 x Z_M at every point:
  8 W(y, 0) = X0 + sg R1 + R2 + sg R3 - 2 D1 - 2 D2,  8 W(y, 1) = X0 + sg R1 - R2 - sg R3 - 2 D1 + 2 D2
(X0, R at y mod v, sg = (-1)^y, D at y).

`z4z2rows.py check <id> ...`: lists and the join (`Z4Z2Join.joinZ`, same search as Lean) per row, with costs.
`z4z2rows.py write <part> <id> ...`: lean/SignedDifferenceSets/Z4Z2JoinRows/Part<part>.lean, settle lines to
scratch/w19/z42/<part>.tsv. `checkh`, `splith <id>`, `testsh`: the same with the Tan search on Delta / 2
(Delta even by Ma's lemma, `Z4Z2Half`; bound 2c, n / 4), the join on the doubled list; split rows go to
Z4Z2HalfRows/<ID>/, notes to scratch/w19/z42b/. `splith2 <cap> <id>`: `splith` with a
heavy first channel's join split over a2 chunks of at most <cap> tests (`Z4Z2JoinSplit`, modules P<k>). Standard library and numpy only; Lean rechecks everything.
"""
import math
import sys

import numpy as np

import kleinjoinrows as kj
import chanpowrows as cp
from a7rows import Search, lean_int, lean_list, wrap
from joinrows import leaves, vec

ROOT = kj.ROOT
FOLDER = "Z4Z2JoinRows"
NL = chr(10)
NODECAP = 5_000  # Tan list-search nodes per declaration (37.8k exceeded the kernel memory at M = 44)
HALF_NODECAP = 2_500  # nodes per declaration in `half` modes (one search part per file)
HALF = False  # `half` modes: search E = Delta / 2 (Delta even by Ma's lemma, Z4Z2Half), bound 2c, n / 4


def full_pt(C, a, b, c, d):
    return kj.full_pt(C, a, b, c, d)


def row_data(R, nid):
    vt, k, lam, ms = R[nid]
    n = k - lam
    m = math.isqrt(n // 4)
    assert 4 * m * m == n and m % 2 == 1
    p = min(d for d in range(2, m + 1) if m % d == 0)
    last = ms[-1]
    v = last
    while v % 2 == 0:
        v //= 2
    assert math.prod(ms) == vt and len(ms) == 2 and ms[0] % 2 == 0 and last % (4 * v) == 0
    M = 4 * v
    assert vt % (8 * v) == 0 and lam >= 0 and math.gcd(v, n) == 1
    c = vt // (8 * v)
    s = math.isqrt(k + lam * (vt - 1))
    assert s * s == k + lam * (vt - 1)
    return dict(nid=nid, vt=vt, k=k, lam=lam, n=n, m=m, ms=ms, v=v, M=M, c=c, t=p, s=s, s2=2 * m,
                A1=[0, 1], a2=[1, 0], u1=[0, 1], u2=[1, 0])


def real_lists(g):
    ds = [g["v"]]
    S0 = Search(ds, 8 * g["c"], g["k"], g["lam"], g["t"], g["s"])
    S1 = Search(ds, 8 * g["c"], g["n"], 0, g["t"], g["s2"])
    L0, L1 = leaves(S0), leaves(S1)
    VL0 = [vec(ds, g["t"], 8 * g["c"], u) for u in L0]
    VL1 = [vec(ds, g["t"], 8 * g["c"], u) for u in L1]
    v = g["v"]
    A = [[tau * E[(y + gm) % v] for y in range(v)] for E in VL1 for gm in range(v) for tau in (1, -1)]
    return S0, S1, L0, L1, VL0, VL1, A


def complex_lists(g):
    """Tan's classes on Z_M (chanpowrows' plan) and, per class, the leaves passing every autocorrelation."""
    M, n, v = g["M"], g["n"], g["v"]
    s = 2 * v
    B = 2 * g["c"] if HALF else 4 * g["c"]
    ns = n // 4 if HALF else n  # the search's n (E's autocorrelation is tgt (n / 4))
    K = cp.kgroup(M, n)
    (T1, T2), _ = cp.two_gens(K, M)
    L1, L2 = cp.order(T1, M), cp.order(T2, M)
    u = pow(T1 * T2 % M, -1, M)
    R1, NF = cp.classes(M, s, T1, L1, T2, L2, True)
    certs, LD = [], []
    for (r, (b2, n2)) in NF:
        gens = [(T1, r[0], r[1]), (T2, b2, n2), (1, s, True)]
        reps, lab, neg, dep, par, gi, zw = cp.forest(M, gens)
        lv, nodes = cp.search(M, B, ns, s, reps, lab, neg, zw)
        fails = cp.leaf_fails(M, B, ns, s, lab, neg, lv)
        good = [lv[i] for i in range(len(lv)) if not fails[i].any()]
        gs = []
        left = fails.any(axis=1) if len(lv) else np.zeros(0, dtype=bool)
        while left.any():
            cnt = fails[left].sum(axis=0)
            gg = int(cnt.argmax())
            gs.append(gg)
            left &= ~fails[:, gg]
        if not gs:
            gs = [0]
        ents = []
        for vs in good:
            db = [B + (-1 if neg[x] else 1) * vs[lab[x]] for x in range(M)]
            if db not in LD:
                LD.append(db)
        kk = max(1, -(-nodes // NODECAP))
        certs.append(dict(b1=r[0], n1=r[1], b2=b2, n2=n2, reps=reps, lab=lab, neg=neg, dep=dep, par=par, gi=gi,
                          zw=zw, gs=gs, k=kk, nodes=nodes, leaves=len(lv), good=len(good)))
    CV = [[(2 if HALF else 1) * (x - B) for x in d] for d in LD]
    CC = []
    for r in range(M):
        for d in CV:
            rot = d[r:] + d[:r]
            if rot not in CC:
                CC.append(rot)
    return dict(T1=T1, T2=T2, L1=L1, L2=L2, u=u, R1=R1, certs=certs, LD=LD, CV=CV, CC=CC, B=B)


def code4(l):
    return tuple(x % 4 for x in l)


def code2(l):
    return tuple(x % 2 for x in l)


def need_v(e, a, b):
    return tuple((-(x + y + z)) % 4 for x, y, z in zip(e, a, b))


def mix(v, M, a, b):
    return [a[y % v] + (1 if y % 2 == 0 else -1) * b[y % v] for y in range(M)]


def need_c(x):
    return tuple((t // 2) % 2 for t in x)


def cyc_v(c, x, d):
    return all((t - 2 * u) % 4 == 0 and -8 * c <= t - 2 * u <= 8 * c for t, u in zip(x, d))


def full_v(c, x, w, d1, d2):
    for t, u, a, b in zip(x, w, d1, d2):
        for S in (t + u - 2 * a - 2 * b, t - u - 2 * a + 2 * b):
            if S % 8 or not -8 * c <= S <= 8 * c:
                return False
    return True


def need_d(x, w, d1):
    return tuple(((t + u - 2 * a) // 2) % 4 for t, u, a in zip(x, w, d1))


def joinz(c, v, M, E0, A, CC):
    """`joinZO` over all of A (Lean's order): a1, a2, a3 (Klein bucket, `kl`), d1 (bucket of the
    parities of (X0 + sg R1) / 2, `cycV`), d2 (bucket of (X0 + sg R1 + R2 + sg R3 - 2 d1) / 2 mod 4), `fV`.
    Returns (no choice, tests, per-a1 tests, real buckets, parity buckets, mod-4 buckets)."""
    BkR, BkC, BkD = {}, {}, {}
    for a in A:
        BkR.setdefault(code4(a), []).append(a)
    for d in CC:
        BkC.setdefault(code2(d), []).append(d)
        BkD.setdefault(code4(d), []).append(d)
    kl = lambda a, b, cc, d: all(full_pt(2 * c, *w) for w in zip(a, b, cc, d))
    ops, per = 0, []
    for a1 in A:
        o1 = 1
        x = mix(v, M, E0, a1)
        b1 = BkC.get(need_c(x), [])
        for a2 in A:
            o1 += 1
            for a3 in BkR.get(need_v(E0, a1, a2), []):
                o1 += 1
                if not kl(E0, a1, a2, a3):
                    continue
                w = mix(v, M, a2, a3)
                for d1 in b1:
                    o1 += 1
                    if not cyc_v(c, x, d1):
                        continue
                    for d2 in BkD.get(need_d(x, w, d1), []):
                        o1 += 1
                        if full_v(c, x, w, d1, d2):
                            return False, ops + o1, per, BkR, BkC, BkD
        per.append(o1)
        ops += o1
    return True, ops, per, BkR, BkC, BkD


def check(R, nid):
    g = row_data(R, nid)
    S0, S1, L0, L1, VL0, VL1, A = real_lists(g)
    cx = complex_lists(g)
    res = [joinz(g["c"], g["v"], g["M"], E0, A, cx["CC"]) for E0 in VL0]
    g.update(S0=S0, S1=S1, L0=L0, L1=L1, VL0=VL0, VL1=VL1, A=A, cx=cx, killed=all(r[0] for r in res),
             ops=[r[1] for r in res], per=[r[2] for r in res], res=res)
    return g


CHUNK = 800  # join tests per declaration (3000 took 8 GB at M = 44)
ASPLIT = None  # `splith2`: a single-a1 chunk over CHUNK is split over a2 chunks of at most ASPLIT tests


def a2_ops(g, i, j):
    """`joinz`'s tests for E0 = VL0[i], a1 = A[j], per a2 (same count as `per`, less the 1 for a1)."""
    c, v, M, A = g["c"], g["v"], g["M"], g["A"]
    E0, a1 = g["VL0"][i], A[j]
    _, _, _, BkR, BkC, BkD = g["res"][i]
    kl = lambda a, b, cc, d: all(full_pt(2 * c, *w) for w in zip(a, b, cc, d))
    x = mix(v, M, E0, a1)
    b1 = BkC.get(need_c(x), [])
    out = []
    for a2 in A:
        o = 1
        for a3 in BkR.get(need_v(E0, a1, a2), []):
            o += 1
            if not kl(E0, a1, a2, a3):
                continue
            w = mix(v, M, a2, a3)
            for d1 in b1:
                o += 1
                if cyc_v(c, x, d1):
                    o += len(BkD.get(need_d(x, w, d1), []))
        out.append(o)
    return out


def jsplit(name, i, k, a, g, args, tail):
    """The chunk `jc{i}_{k}` (a1 = A[a] alone) from a2 chunks `jp{i}_{k}_{m}` (`Z4Z2JoinSplit`)."""
    ops = a2_ops(g, i, a)
    cuts, acc = [0], 0
    for j, t in enumerate(ops):
        if acc + t > ASPLIT and j > cuts[-1]:
            cuts.append(j)
            acc = 0
        acc += t
    cuts.append(len(ops))
    o = f"(({name}A.drop {a}).take 1)"
    out = []
    for m, (p, q) in enumerate(zip(cuts, cuts[1:])):
        out.append(f"theorem {name}_jp{i}_{k}_{m} :\n    joinZO {args} {o}\n"
                   f"      (({name}A.drop {p}).take {q - p}) {name}BR {name}BC {name}BD = true := by\n"
                   f"  decide +kernel\n\n")
    proof = (f"(by decide +kernel : joinZO {args} {o}\n"
             f"        ({name}A.drop {len(ops)}) {name}BR {name}BC {name}BD = true)")
    for m in reversed(range(len(cuts) - 1)):
        proof = f"(joinZO_a_step {name}_jp{i}_{k}_{m}\n      {proof})"
    out.append(f"theorem {name}_jc{i}_{k} :\n    joinZO {args} {o}\n      {tail} = true :=\n"
               f"  joinZO_of_drop_zero {proof}\n\n")
    return out


def lean_bool(b):
    return "true" if b else "false"


def check_full(R, nid):
    """`check` plus the Lean buckets of rots M B LD (rotations with repeats; buckets without)."""
    g = check(R, nid)
    cx = g["cx"]
    M, B = g["M"], cx["B"]
    CCr = [[(2 if HALF else 1) * (d[(y + r) % M] - B) for y in range(M)] for d in cx["LD"] for r in range(M)]
    BkC, BkD = {}, {}
    for d in CCr:
        for Bk, key in ((BkC, code2(d)), (BkD, code4(d))):
            lst = Bk.setdefault(key, [])
            if d not in lst:
                lst.append(d)
    g.update(BkC=BkC, BkD=BkD)
    return g


def code_n(key):
    return sum(x * 4 ** y for y, x in enumerate(key))


def jproof(name, i, g):
    per = g["per"][i]
    cuts, acc = [0], 0
    for j, t in enumerate(per):
        if acc + t > CHUNK and j > cuts[-1]:
            cuts.append(j)
            acc = 0
        acc += t
    cuts.append(len(per))
    args = f"{g['c']} {g['v']} {g['M']} {name}V0_{i}"
    tail = f"{name}A {name}BR {name}BC {name}BD"
    out = []
    for k, (a, b) in enumerate(zip(cuts, cuts[1:])):
        if ASPLIT and b - a == 1 and per[a] > CHUNK:
            out += jsplit(name, i, k, a, g, args, tail)
            continue
        out.append(f"theorem {name}_jc{i}_{k} :\n    joinZO {args} (({name}A.drop {a}).take {b - a})\n"
                   f"      {tail} = true := by\n  decide +kernel\n\n")
    out.append(f"theorem {name}_jz{i} :\n    joinZO {args} ({name}A.drop {len(per)}) {tail} = true := by\n"
               f"  decide +kernel\n\n")
    proof = f"{name}_jz{i}"
    for k in reversed(range(len(cuts) - 1)):
        proof = f"(joinZO_drop_step {name}_jc{i}_{k}\n      {proof})"
    out.append(f"theorem {name}_j{i} :\n    joinZ {args} {name}A (rots {g['M']} {4 * g['c']} {name}LD)\n"
               f"      {name}BR {name}BC {name}BD = true := by\n"
               f"  simp only [joinZ, {name}_bkr, {name}_bkc, {name}_bkd, Bool.true_and]\n"
               f"  exact {proof}\n")
    return "".join(out)


def cert_lines(cn, ct):
    w = lambda pre, xs: cp.wrap(pre, xs, indent="    ")
    lines = [f"def {cn} : Cert where", f"  b₁ := {ct['b1']}", f"  n₁ := {lean_bool(ct['n1'])}",
             f"  b₂ := {ct['b2']}", f"  n₂ := {lean_bool(ct['n2'])}"]
    for key in ("reps", "lab", "dep", "par", "gi", "gs"):
        lines.append(w(f"  {key} := ", [str(x) for x in ct[key]]))
    lines.append(w("  neg := ", [lean_bool(x) for x in ct["neg"]]))
    lines.append(w("  zw := ", [f"({a}, {b}, {c})" for a, b, c in ct["zw"]]))
    lines.append(f"  k := {ct['k']}")
    return lines


def long_def(name, ty, items, doc=""):
    return (f"set_option maxHeartbeats 0 in\n-- a long literal\n{doc}def {name} : {ty} :=\n"
            + wrap(lean_list(items), "  ", "    ") + "\n")


def theorem(g, part, control=False):
    name = g["nid"].lower()
    cx = g["cx"]
    v, M, c, t, k, lam, n = g["v"], g["M"], g["c"], g["t"], g["k"], g["lam"], g["n"]
    C8, B = 8 * c, 4 * c
    ds = f"[{v}]"
    zv = lambda vec: f"zs{part} {lean_list([x + 64 for x in vec])}"
    nexpr = f"((({k} : ℕ) : ℤ) - {lean_int(lam)}).toNat"
    T1, T2 = cx["T1"], cx["T2"]
    out = []
    doc = (f"{g['nid']}: Grp {lean_list(g['ms'])}, V = ZMod {v}, M = {M}, c = {c}, x ↦ {t}x on V, Tan "
           f"T = {T1}, {T2}; {len(g['L0'])} contractions, {len(g['L1'])} channels, {len(cx['LD'])} "
           f"order-4 differences, {sum(g['ops'])} join tests")
    out.append(wrap(f"/-- {doc}. -/", "", "", 95))
    out.append(f"def {name}L0 : List (List ℕ) :=\n{wrap(lean_list([lean_list(u) for u in g['L0']]), '  ', '    ')}\n")
    out.append(f"/-- {g['nid']}'s fixed channels of order 2. -/")
    out.append(f"def {name}L1 : List (List ℕ) :=\n{wrap(lean_list([lean_list(u) for u in g['L1']]), '  ', '    ')}\n")
    out.append(kj.list_thm(name, "l0", ds, C8, k, lam, t, g["s"], name + "L0", g["S0"]))
    out.append(kj.list_thm(name, "l1", ds, C8, n, 0, t, g["s2"], name + "L1", g["S1"]))
    for i, x in enumerate(g["VL0"]):
        out.append(f"def {name}V0_{i} : List ℤ :=\n{wrap(zv(x), '  ', '    ')}\n")
    out.append(f"def {name}VL0 : List (List ℤ) :=\n"
               f"{wrap(lean_list([f'{name}V0_{i}' for i in range(len(g['VL0']))]), '  ', '    ')}\n")
    out.append(long_def(f"{name}VL1", "List (List ℤ)", [zv(x) for x in g["VL1"]]))
    out.append(long_def(f"{name}A", "List (List ℤ)", [zv(a) for a in g["A"]]))
    BkR = g["res"][0][3]
    for nm2, Bk in (("BR", BkR), ("BC", g["BkC"]), ("BD", g["BkD"])):
        out.append(long_def(f"{name}{nm2}", "List (ℕ × List (List ℤ))",
                            [f"({code_n(kk)}, {lean_list([zv(x) for x in bk])})" for kk, bk in Bk.items()]))
    out.append(f"theorem {name}_v0 :\n    onGrp {ds} (fun v add =>\n      decide ({name}L0.map (vecOf v add {t} {C8}) = "
               f"{name}VL0)) = true := by\n  decide +kernel\n")
    out.append(f"theorem {name}_v1 :\n    onGrp {ds} (fun v add =>\n      decide ({name}L1.map (vecOf v add {t} {C8}) = "
               f"{name}VL1)) = true := by\n  decide +kernel\n")
    out.append(f"theorem {name}_a :\n    onGrp {ds} (fun v add => decide (cands v add {name}VL1 = {name}A)) = true := by\n"
               f"  decide +kernel\n")
    out.append(f"theorem {name}_bkr : Klein3.bucketsOK {v} {name}A {name}BR = true := by\n  decide +kernel\n")
    out.append(long_def(f"{name}LD", "List (List ℕ)", [lean_list(d) for d in cx["LD"]],
                        f"/-- {g['nid']}'s order-4 differences `2c' + Δ` on `ZMod {M}` (listed leaves). -/\n"))
    if HALF:
        out.append(f"/-- {g['nid']}'s order-4 differences `4c' + Δ` (doubled). -/\n"
                   f"def {name}LD2 : List (List ℕ) := dbl {name}LD\n")
    nld = len(cx["LD"])
    for q, nm2 in ((2, "BC"), (4, "BD")):
        t2 = "bkc" if q == 2 else "bkd"
        for i in range(nld):
            out.append(f"theorem {name}_{t2}_{i} :\n    bucketsQ {q} (rots {M} {B} [{name}LD.getD {i} []]) "
                       f"{name}{nm2} = true := by\n  decide +kernel\n")
        ex = wrap(", ".join(f"{name}_{t2}_{i}" for i in range(nld)) + "]", "    exacts [", "      ")
        out.append(f"theorem {name}_{t2} : bucketsQ {q} (rots {M} {B} {name}LD) {name}{nm2} = true :=\n"
                   f"  bucketsQ_rots fun i hi => by\n    have : i < {nld} := hi\n    interval_cases i\n{ex}\n")
    cnames = []
    for j, ct in enumerate(cx["certs"]):
        cn = f"{name}_c{j}"
        cnames.append(cn)
        out.append(f"/-- {g['nid']}, class {j}: shifts ({ct['b1']}, {lean_bool(ct['n1'])}), ({ct['b2']}, "
                   f"{lean_bool(ct['n2'])}); {len(ct['reps'])} orbits, {ct['leaves']} leaves, "
                   f"{ct['good']} listed. -/")
        out.extend(cert_lines(cn, ct))
        out.append("")
        out.append(f"theorem {cn}_orb : OrbOK {M} (gensOf {T1} {T2} (2 * {v}) (2 == 2) {cn}) {cn}.reps\n"
                   f"    {cn}.lab {cn}.neg {cn}.dep {cn}.par {cn}.gi {cn}.zw := by\n  decide +kernel\n")
        for i in range(ct["k"]):
            out.append(f"theorem {cn}_s{i} : searchL {M} (2 * (2 * {c})) {nexpr} (2 * {v})\n"
                       f"    {cn}.reps {cn}.lab {cn}.neg {cn}.zw {cn}.gs {name}LD {cn}.k {i} =\n      true := by\n"
                       f"  decide +kernel\n")
        parts = wrap(", ".join(f"{cn}_s{i}" for i in range(ct["k"])) + "]⟩", "    exacts [", "      ")
        out.append(f"theorem {cn}_ok : CertLOK {M} (2 * (2 * {c})) {nexpr} (2 * {v}) {T1} {T2}\n"
                   f"    (2 == 2) {name}LD {cn} :=\n  ⟨{cn}_orb, by decide, fun i hi => by\n"
                   f"    have : i < {ct['k']} := hi\n    interval_cases i\n{parts}\n")
    out.append(cp.wrap(f"def {name}_cl : List Cert := ", cnames, indent="  ") + "\n")
    out.append(f"theorem {name}_certs : ∀ ct ∈ {name}_cl,\n    CertLOK {M} (2 * (2 * {c})) {nexpr} (2 * {v}) "
               f"{T1} {T2} (2 == 2) {name}LD ct := by\n  intro ct hct\n"
               f"  simp only [{name}_cl, List.mem_cons, List.not_mem_nil, or_false] at hct\n"
               f"  rcases hct with {' | '.join(['rfl'] * len(cnames))}\n"
               f"  exacts [{', '.join(x + '_ok' for x in cnames)}]\n")
    R1 = [f"({b}, {lean_bool(gg)})" for b, gg in cx["R1"]]
    out.append(f"theorem {name}_ch :\n    ChanList {M} {k} {lean_int(lam)} 2 1 {v} (2 * {v}) {T1} {cx['L1']} {T2} "
               f"{cx['L2']} {cx['u']}\n" + cp.wrap("      ", R1, indent="      ") + f" {name}_cl := by\n"
               f"  decide +kernel\n")
    if control:
        return halfify("\n".join(out) + "\n" + control_tail(g, name), g)
    for i in range(len(g["VL0"])):
        out.append(jproof(name, i, g))
    js = [f"{name}_j{i}" for i in range(len(g["VL0"]))]
    ms = lean_list(g["ms"])
    out.append(f"""/-- {g['nid']} has no SDS (the order-8 join on Z4 × Z2 × V). -/
theorem {name}_not_hasSDS (inst : Fintype (Grp {ms})) :
    ¬ @HasSDS (Grp {ms}) _ inst {k} {lean_int(lam)} :=
  not_hasSDS_of_z4z2Row (ms := {ms}) (A₁ := {lean_list(g['A1'])}) (a₂ := {lean_list(g['a2'])})
    (us₁ := {lean_list(g['u1'])}) (us₂ := {lean_list(g['u2'])}) (v := {v}) (M := {M}) (c := {c})
    (k := {k}) (n := {n}) (t := {t}) (lam := {lean_int(lam)}) (s₀ := {g['s']}) (s₂ := {g['s2']})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    {name}_l0 {name}_l1 {name}_v0 {name}_v1 {name}_a {name}_ch {name}_certs rfl
    (by decide +kernel)
    (BkR := {name}BR) (BkC := {name}BC) (BkD := {name}BD) (fun E₀ hE => by
      simp only [{name}VL0, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with {" | ".join("rfl" for _ in js)}
      exacts [{", ".join(js)}]) inst
""")
    return halfify("\n".join(out), g)


def self_conj_exp(v):
    """The least i > 0 with v | 2^i + 1 (2 self-conjugate on ZMod v)."""
    return next(i for i in range(1, v + 1) if (2 ** i + 1) % v == 0)


def halfify(text, g):
    """`half` modes: the searches on Δ / 2 (bound 2c, n / 4), the join on `dbl LD`, the row by
    `not_hasSDS_of_z4z2RowHalf`."""
    if not HALF:
        return text
    name = g["nid"].lower()
    v, M, c, k, lam, n = g["v"], g["M"], g["c"], g["k"], g["lam"], g["n"]
    nexpr = f"((({k} : ℕ) : ℤ) - {lean_int(lam)}).toNat"
    for kw in ("searchL", "CertLOK"):
        text = text.replace(f"{kw} {M} (2 * (2 * {c})) {nexpr} (2 * {v})", f"{kw} {M} (2 * {c}) {n // 4} (2 * {v})")
    text = text.replace(f"rots {M} {4 * c} [{name}LD.getD", f"rots {M} {4 * c} [{name}LD2.getD")
    text = text.replace(f"rots {M} {4 * c} {name}LD", f"rots {M} {4 * c} {name}LD2")
    text = text.replace(f"rots {M} {4 * c} {name}LD22", f"rots {M} {4 * c} {name}LD2")
    if "not_hasSDS_of_z4z2Row (ms" in text:
        assert v % 2 == 1 and n % 4 == 0
        text = text.replace("not_hasSDS_of_z4z2Row (ms", "not_hasSDS_of_z4z2RowHalf (ms")
        text = text.replace(f"(s₂ := {g['s2']})\n", f"(s₂ := {g['s2']})\n    (n' := {n // 4}) (i := {self_conj_exp(v)})\n")
        text = text.replace(f"    {name}_l0 {name}_l1", f"    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
                            f"    {name}_l0 {name}_l1")
        text = text.replace("(the order-8 join on Z4 × Z2 × V)", "(the order-8 join on Z4 × Z2 × V, halved lists)")
    return text


def control_tail(g, name):
    """A control: its buckets pass and `joinZ` finds a choice (it stays alive); broken lists are refused."""
    cx = g["cx"]
    v, M, c, t, k, lam, n = g["v"], g["M"], g["c"], g["t"], g["k"], g["lam"], g["n"]
    B = 4 * c
    Bs = cx["B"]  # the search's bound (2c in `half` modes)
    nexpr = f"((({k} : ℕ) : ℤ) - {lean_int(lam)}).toNat"
    alive = [i for i, r in enumerate(g["res"]) if not r[0]]
    i = min(alive, key=lambda j: g["ops"][j])
    out = [f"/-- {g['nid']} stays alive: the join finds a choice at `{name}V0_{i}`. -/",
           f"example : joinZO {c} {v} {M} {name}V0_{i} ({name}A.drop 0) {name}A {name}BR {name}BC\n"
           f"    {name}BD = false := by\n  decide +kernel\n"]
    if M <= 20:
        out.append(f"example : bucketsQ 2 (rots {M} {B} {name}LD) {name}BC = true ∧\n"
                   f"    bucketsQ 4 (rots {M} {B} {name}LD) {name}BD = true ∧\n"
                   f"    Klein3.bucketsOK {v} {name}A {name}BR = true := by\n  decide +kernel\n")
    out += [f"/-- A channel list missing an entry is refused. -/",
           f"example : onGrp [{v}] (fun v add =>\n    cosetListCheck v add {8 * c} {n} 0 {t} {g['s2']} {name}L1.tail) = false := by\n"
           f"  decide +kernel\n"]
    for j, ct in enumerate(cx["certs"] if M <= 20 else []):
        if ct["good"]:
            d0 = next(d for d in cx["LD"] if all(d[x] == Bs + (-1 if ct["neg"][x] else 1) * (d[ct["reps"][ct["lab"][x]]] - Bs)
                                                for x in range(M)))
            idx = cx["LD"].index(d0)
            vs = [d0[r] - Bs for r in ct["reps"]]
            part = cp.codeV(vs) % ct["k"]
            out.append(f"/-- The order-4 list missing entry {idx} is refused by class {j}'s search. -/")
            out.append(f"example : searchL {M} (2 * (2 * {c})) {nexpr} (2 * {v}) {name}_c{j}.reps {name}_c{j}.lab\n"
                       f"    {name}_c{j}.neg {name}_c{j}.zw {name}_c{j}.gs ({name}LD.eraseIdx {idx}) {name}_c{j}.k {part} =\n"
                       f"      false := by\n  decide +kernel\n")
            break
    if len(cx["certs"]) > 1 and M <= 20:
        R1 = [f"({b}, {lean_bool(gg)})" for b, gg in cx["R1"]]
        out.append(f"/-- A class dropped: the cover fails. -/")
        out.append(f"example : ¬ ChanList {M} {k} {lean_int(lam)} 2 1 {v} (2 * {v}) {cx['T1']} {cx['L1']} {cx['T2']} "
                   f"{cx['L2']} {cx['u']}\n" + cp.wrap("      ", R1, indent="      ") + f" {name}_cl.tail := by\n"
                   f"  decide +kernel\n")
    return "\n".join(out)


def write_tests(R, ctl):
    import re
    blocks = []
    for nid in ctl:
        g = check_full(R, nid)
        text = theorem(g, "T", control=True)
        if g["M"] > 20:  # large controls: data, real lists and the alive join only
            keep = []
            for b in re.split(r"\n\n(?=(?:/--|theorem|def|set_option|example))", text):
                m = re.search(r"^theorem (\S+)", b, re.M)
                if m and re.search(r"_c\d+_(orb|s\d+|ok)$|_certs$|_ch$|_bk[cd](_\d+)?$", m.group(1)):
                    continue
                if not m and re.search(r"^def \S+_c\d+ : Cert|^def \S+_cl :", b, re.M):
                    continue
                keep.append(b)
            text = "\n\n".join(keep)
        blocks.append(text)
    if HALF:
        return write_tests_half(blocks)
    text = f"""module

public import SignedDifferenceSets.Z4Z2Join

/-!
# Tests for the order-8 join on Z4 × Z2 × V (R87)

Controls stay alive: O130's parameters `(80, 50, 14)` on `Z4 × Z20`, N5886 (O215's parameters
`(160, 40, 4)`), R80's CW(52, 36) embedded in `Z4 × Z2 × Z13` (`(104, 36, 0)` on `Z2 × Z52`)
and the open row N7411 (alive in R87's join): the join `joinZO` finds a choice. For the first
two the lists are also certified complete (`cosetListCheck`, the Tan list search, `ChanList`)
and their buckets pass; a channel list missing an entry, an order-4 list missing an entry and a
cover missing a class are refused. The two large controls carry their real lists (certified)
and their order-4 lists as data (completeness at `M = 44, 52` is the rows' job).
Generated by `solver/z4z2rows.py tests`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.Z4Z2Join

open CosetSearch KleinJoin Klein3 ChannelPowSearch SignedDifferenceSets.Z4Z2Join

set_option maxRecDepth 100000
set_option Elab.async false

/-- Vectors written shifted into ℕ (cheap to elaborate). -/
def zsT (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ) - 64

{NL.join(blocks)}
end SignedDifferenceSets.Tests.Z4Z2Join
"""
    (ROOT / "lean" / "SignedDifferenceSets" / "Tests" / "Z4Z2Join.lean").write_text(text, encoding="utf-8",
                                                                                     newline="\n")


def write_tests_half(blocks):
    text = f"""module

public import SignedDifferenceSets.Z4Z2Half

/-!
# Tests for the order-8 join on Z4 × Z2 × V with halved lists (R87 E1)

As `Tests.Z4Z2Join`, with the order-4 lists from the search on `Δ / 2` (bound `2c`, `n / 4`,
`Z4Z2Half`) and the join on their doubles: the controls stay alive (O130's parameters
`(80, 50, 14)` on `Z4 × Z20`, N5886 (O215's parameters `(160, 40, 4)`), CW(52, 36) in
`Z2 × Z52`, N7411); for the first two the lists are certified complete and their buckets pass; a
channel list missing an entry, a halved order-4 list missing an entry and a cover missing a class
are refused. Generated by `solver/z4z2rows.py testsh`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.Z4Z2Half

open CosetSearch KleinJoin Klein3 ChannelPowSearch SignedDifferenceSets.Z4Z2Join

set_option maxRecDepth 100000
set_option Elab.async false

/-- Vectors written shifted into ℕ (cheap to elaborate). -/
def zsT (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ) - 64

{NL.join(blocks)}
end SignedDifferenceSets.Tests.Z4Z2Half
"""
    (ROOT / "lean" / "SignedDifferenceSets" / "Tests" / "Z4Z2Half.lean").write_text(text, encoding="utf-8",
                                                                                     newline="\n")


def write(R, part, ids):
    rows = []
    for nid in ids:
        g = check_full(R, nid)
        if not g["killed"]:
            raise ValueError(f"{nid}: the join has a solution")
        rows.append(g)
        print(nid, "L0", len(g["L0"]), "L1", len(g["L1"]), "LD", len(g["cx"]["LD"]), "ops", g["ops"], flush=True)
    out_dir = ROOT / "lean" / "SignedDifferenceSets" / FOLDER
    out_dir.mkdir(exist_ok=True)
    body = "\n".join(theorem(g, part) for g in rows)
    intro = wrap(f"{len(rows)} rows ({', '.join(g['nid'] for g in rows)}), each closed by "
                 f"`not_hasSDS_of_z4z2Row`: the contraction and the real channels on V (lists complete by "
                 f"`cosetListCheck`) and the order-4 channel differences on ZMod M (lists complete by the Tan "
                 f"search `searchL`) admit no choice meeting the coset sums of Z4 × Z2 × V at every point "
                 f"(generated by `solver/z4z2rows.py`).", "", "")
    (out_dir / f"Part{part}.lean").write_text(f"""module

public import SignedDifferenceSets.Z4Z2Join

/-!
# Rows killed by the order-8 join on Z4 × Z2 × V (G2 round 3, R87), part {part}

{intro}
-/

@[expose] public section

namespace SignedDifferenceSets.{FOLDER}

open CosetSearch KleinJoin Klein3 ChannelPowSearch Z4Z2Join

set_option maxRecDepth 100000
set_option Elab.async false

/-- Vectors written shifted into ℕ (cheap to elaborate). -/
def zs{part} (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ) - 64

{body}
end SignedDifferenceSets.{FOLDER}
""", encoding="utf-8", newline="\n")
    tsv = ROOT / "scratch" / "w19" / "z42" / f"{part}.tsv"
    tsv.parent.mkdir(exist_ok=True)
    with open(tsv, "w", encoding="utf-8", newline="\n") as f:
        for g in rows:
            f.write(f"{g['nid']}\tnone\tG2 round 3 (R87 Angles 2-3): contraction, three real channels (C10 lists) "
                    f"and two order-4 channels (Tan u = 4 lists, C82) on Z4 x Z2 x V admit no choice meeting "
                    f"the mod-8 coset sums; lean/SignedDifferenceSets/{FOLDER}/Part{part}.lean\t"
                    f"SignedDifferenceSets.{FOLDER}.{g['nid'].lower()}_not_hasSDS\n")


SPLIT_S = 2  # Tan search parts per file
SPLIT_B = 8  # bucket checks per file
SPLIT_J = 2  # join chunks per file


def write_split(R, nid):
    """One row over several modules (memory grows across the declarations of one file):
    `<Nid>/Data` (lists, vectors, buckets, certificates, cheap checks), `<Nid>/Bk` (order-4 buckets),
    `<Nid>/S<k>` (Tan list-search parts), `<Nid>/J<k>` (join chunks), `<Nid>/Row` (the row theorem)."""
    import re
    g = check_full(R, nid)
    if not g["killed"]:
        raise ValueError(f"{nid}: the join has a solution")
    tag = nid.upper()
    part = tag.lower()
    text = theorem(g, part)
    blocks = re.split(r"\n\n(?=(?:/--|theorem|def|set_option|example))", text.strip("\n"))
    data, bk, ss, js, row, jp = [], [], [], [], [], []
    for b in blocks:
        m = re.search(r"^theorem (\S+)", b, re.M)
        if not m:
            data.append(b)
            continue
        nm = m.group(1)
        if ASPLIT and re.search(r"_jp\d+_\d+_\d+$", nm):
            jp.append(b)
        elif ASPLIT and "joinZO_a_step" in b:
            row.append(b)
        elif re.search(r"_c\d+_s\d+$", nm):
            ss.append(b)
        elif re.search(r"_(jc\d+_\d+|jz\d+)$", nm):
            js.append(b)
        elif re.search(r"_bk[cd]_\d+$", nm):
            bk.append(b)
        elif re.search(r"(_c\d+_ok|_certs|_j\d+|_not_hasSDS|_bk[cd])$", nm):
            row.append(b)
        else:
            data.append(b)
    out_dir = ROOT / "lean" / "SignedDifferenceSets" / FOLDER / tag
    out_dir.mkdir(parents=True, exist_ok=True)
    mod = f"SignedDifferenceSets.{FOLDER}.{tag}"

    def emit(fname, imports, title, items, zs=False):
        imp = "\n".join(f"public import {i}" for i in imports)
        zdef = f"\n/-- Vectors written shifted into ℕ (cheap to elaborate). -/\ndef zs{part} (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ) - 64\n" if zs else ""
        body = "\n\n".join(items)
        (out_dir / f"{fname}.lean").write_text(f"""module

{imp}

/-!
# {nid}, the order-8 join on Z4 × Z2 × V (R87): {title}

Generated by `solver/z4z2rows.py split {nid}`.
-/

@[expose] public section

namespace SignedDifferenceSets.{FOLDER}

open CosetSearch KleinJoin Klein3 ChannelPowSearch Z4Z2Join

set_option maxRecDepth 100000
set_option Elab.async false
{zdef}
{body}

end SignedDifferenceSets.{FOLDER}
""", encoding="utf-8", newline="\n")
        return f"{mod}.{fname}"

    base = "SignedDifferenceSets.Z4Z2Half" if HALF else "SignedDifferenceSets.Z4Z2Join"
    mods = [emit("Data", [base], "lists, vectors, buckets, certificates", data, zs=True)]
    deps = []
    for k in range(0, len(bk), SPLIT_B):
        deps.append(emit(f"B{k // SPLIT_B:02d}", [mods[0]], "order-4 bucket checks", bk[k:k + SPLIT_B]))
    for k in range(0, len(ss), SPLIT_S):
        deps.append(emit(f"S{k // SPLIT_S:02d}", [mods[0]], "Tan list-search parts", ss[k:k + SPLIT_S]))
    for k in range(0, len(js), SPLIT_J):
        deps.append(emit(f"J{k // SPLIT_J:02d}", [mods[0]], "join chunks", js[k:k + SPLIT_J]))
    for k, b in enumerate(jp):
        deps.append(emit(f"P{k:02d}", [mods[0]], "join chunks of one first channel", [b]))
    final = emit("Row", deps + (["SignedDifferenceSets.Z4Z2JoinSplit"] if ASPLIT else []), "the row theorem", row)
    print(nid, "modules", len(deps) + 2, "ops", g["ops"], flush=True)
    sdir = ROOT / "scratch" / "w19" / ("z42b" if HALF else "z42")
    sdir.mkdir(exist_ok=True)
    tsv = sdir / f"{tag}.tsv"
    half = " on Delta/2 (Delta even by Ma's lemma, R87 E1)" if HALF else ""
    tsv.write_text(f"{nid}\tnone\tG2 round 3 (R87 Angles 2-3): contraction, three real channels (C10 lists) and two "
                   f"order-4 channels (Tan u = 4 lists, C82{half}) on Z4 x Z2 x V admit no choice meeting the mod-8 coset "
                   f"sums; lean/SignedDifferenceSets/{FOLDER}/{tag}/Row.lean\t"
                   f"SignedDifferenceSets.{FOLDER}.{nid.lower()}_not_hasSDS\n", encoding="utf-8", newline="\n")
    (sdir / f"{tag}.mods").write_text("\n".join([mods[0]] + deps + [final]) + "\n",
                                                                 encoding="utf-8", newline="\n")


def main():
    global HALF
    R = kj.fam_rows()
    if sys.argv[1] == "splith2":  # `splith` with heavy first channels split over a2 (ASPLIT tests each)
        global ASPLIT
        ASPLIT = int(sys.argv[2])
        del sys.argv[2]
        sys.argv[1] = "splith"
    if sys.argv[1] in ("checkh", "splith", "testsh"):
        HALF = True
        global FOLDER, NODECAP
        FOLDER = "Z4Z2HalfRows"
        NODECAP = HALF_NODECAP
        global SPLIT_S
        SPLIT_S = 1
        sys.argv[1] = sys.argv[1][:-1]
    if sys.argv[1] == "check":
        for nid in sys.argv[2:]:
            g = check(R, nid)
            cx = g["cx"]
            print(nid, g["ms"], "v", g["v"], "c", g["c"], "t", g["t"], "L0", len(g["L0"]), "L1", len(g["L1"]),
                  "A", len(g["A"]), "T", (cx["T1"], cx["T2"]), "classes", len(cx["certs"]),
                  "nodes", [ct["nodes"] for ct in cx["certs"]], "LD", len(cx["LD"]), "CC", len(cx["CC"]),
                  "ops", g["ops"], "killed", g["killed"], flush=True)
    elif sys.argv[1] == "write":
        write(R, sys.argv[2], sys.argv[3:])
    elif sys.argv[1] == "split":
        for nid in sys.argv[2:]:
            write_split(R, nid)
    elif sys.argv[1] == "tests":
        R["O130"] = (80, 50, 14, [4, 20])
        R["CW104"] = (104, 36, 0, [2, 52])
        write_tests(R, ["O130", "N5886", "CW104", "N7411"])


if __name__ == "__main__":
    main()
