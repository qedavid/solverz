"""Channel search at order q = p^(b+1) (C82): Lean row files for lean/SignedDifferenceSets/ChanPowRows/.

A row SDS(v, k, lam) on Grp ms with a cyclic quotient ZMod m (m = q w, m | last factor), fibre c,
n = k - lam prime to w. Delta = F(. + s) - F on ZMod m (s = m / p). Two units T1, T2 of the Kronecker
group with T = 1 mod p (T2 = 1 if one suffices) give Delta(T x + b) = +-Delta(x); with x -> x + s
(sign -) when p = 2. The classes of shifts (b1, b2) up to translation (`CoverOK`), per class the orbit
forest (`OrbOK`) and the weight-pruned search with the autocorrelation leaf (`searchD`), split by
`codeV % k`. Usage:
  python solver/chanpowrows.py --probe ID ...        leaves / verdict per row (no files)
  python solver/chanpowrows.py --emit PART ID ...    write ChanPowRows/PartNN.lean
  python solver/chanpowrows.py --settle PART ...     settle lines of the parts' rows
"""
import csv, math, pathlib, sys, itertools
import numpy as np

sys.stdout.reconfigure(encoding="utf-8")
ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT = ROOT / "lean" / "SignedDifferenceSets" / "ChanPowRows"
ROWS = ROOT / "scratch" / "ideator" / "tanshort" / "groups.tsv"
NODECAP = 400_000  # search nodes per kernel check


def factor(x):
    f, d = {}, 2
    while d * d <= x:
        while x % d == 0:
            f[d] = f.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return f


def order(T, m):
    x, o = T % m, 1
    while x != 1 % m:
        x = x * T % m
        o += 1
    return o


def closure(gs, m):
    H = {1 % m}
    fr = [1 % m]
    while fr:
        x = fr.pop()
        for g in gs:
            y = x * g % m
            if y not in H:
                H.add(y)
                fr.append(y)
    return H


def kron_ok(m, t, n):
    """KronOK m t n exactly as in Lean."""
    for q in range(n + 1):
        if q < 2 or n % q or any(q % d == 0 for d in range(2, q)):
            continue
        ok = False
        for a in range(m + 1):
            if m % q ** a:
                break
            M = m // q ** a
            if any(t % m % M == pow(q, e, M) % M for e in range(m)):
                ok = True
                break
        if not ok:
            return False
    return True


def kgroup(m, n):
    return [T for T in range(1, m) if math.gcd(T, m) == 1 and kron_ok(m, T, n)]


def two_gens(S, m):
    """At most two generators of a large subgroup of S: the best pair by generated size."""
    S = sorted(S, key=lambda T: -order(T, m))
    best = ([1 % m, 1 % m], 1)
    for T1 in S[:40]:
        for T2 in [1 % m] + S[:40]:
            sz = len(closure([T1, T2], m))
            if sz > best[1]:
                best = ([T1, T2], sz)
        if best[1] == len(S):
            break
    return best


def geom(A, L):
    return sum(A ** i for i in range(L))


def adm(m, s, A, L, b, ng):
    N = geom(A, L)
    if ng and L % 2 == 1:
        return N * b % m == s % m
    return N * b % m == 0


def match(m, s, fl, b, ng, b2, ng2):
    return (b == b2 and ng == ng2) or (fl and b2 == (b + s) % m and ng2 == (not ng))


def classes(m, s, T1, L1, T2, L2, fl):
    R1 = []
    for b in range(m):
        for ng in (False, True):
            if not adm(m, s, T1, L1, b, ng):
                continue
            if any(match(m, s, fl, (b + T1 * x + (m - 1) * x) % m, ng, r[0], r[1])
                   for x in range(m) for r in R1):
                continue
            R1.append((b, ng))
    ker = [x for x in range(m) if (T1 * x + (m - 1) * x) % m == 0]
    NF = []
    for r in R1:
        for b in range(m):
            for ng in (False, True):
                if not adm(m, s, T2, L2, b, ng):
                    continue
                if (T1 * b + r[0]) % m != (T2 * r[0] + b) % m:
                    continue
                if any(c[0] == r and match(m, s, fl, (b + T2 * x + (m - 1) * x) % m, ng, c[1][0], c[1][1])
                       for x in ker for c in NF):
                    continue
                NF.append((r, (b, ng)))
    return R1, NF


def forest(m, gens):
    lab = [-1] * m
    neg = [False] * m
    dep = [0] * m
    par = [0] * m
    gi = [0] * m
    reps, zw = [], []
    for x0 in range(m):
        if lab[x0] >= 0:
            continue
        l = len(reps)
        reps.append(x0)
        lab[x0] = l
        queue = [x0]
        zero = False
        while queue:
            x = queue.pop(0)
            for i, (A, b, ng) in enumerate(gens):
                y = (A * x + b) % m
                sy = neg[x] ^ ng
                if lab[y] < 0:
                    lab[y], neg[y], dep[y], par[y], gi[y] = l, sy, dep[x] + 1, x, i
                    queue.append(y)
                elif neg[y] != sy and not zero:
                    zero = True
                    zw.append((l, x, i))
    # relabel: zero orbits last, then by size descending
    size = [lab.count(l) for l in range(len(reps))]
    zl = {e[0] for e in zw}
    order_ = sorted(range(len(reps)), key=lambda l: (l in zl, -size[l], l))
    new = {l: j for j, l in enumerate(order_)}
    lab = [new[l] for l in lab]
    reps = [reps[l] for l in order_]
    zw = sorted((new[l], x, i) for (l, x, i) in zw)
    return reps, lab, neg, dep, par, gi, zw


def search(m, B, n, s, reps, lab, neg, zw, cap=50_000_000):
    """goD's enumeration: leaves (weight exactly 2n) and nodes; leaves as value lists."""
    J = len(reps)
    zl = {e[0] for e in zw}
    items = [(lab.count(l), l in zl) for l in range(J)]
    caps = [0] * (J + 1)
    for j in range(J - 1, -1, -1):
        caps[j] = caps[j + 1] + (0 if items[j][1] else items[j][0] * B * B)
    vals = list(range(-B, B + 1))
    leaves = []
    nodes = 0
    acc = []

    def go(j, rem):
        nonlocal nodes
        nodes += 1
        if nodes > cap:
            raise OverflowError
        if j == J:
            if rem == 0:
                leaves.append(list(acc))
            return
        sz, z = items[j]
        if z:
            acc.append(0)
            go(j + 1, rem)
            acc.pop()
            return
        if rem < 0 or caps[j] < rem:
            return
        for v in vals:
            acc.append(v)
            go(j + 1, rem - sz * v * v)
            acc.pop()

    go(0, 2 * n)
    return leaves, nodes


def leaf_fails(m, B, n, s, lab, neg, leaves):
    """Per leaf: the boolean vector of failing shifts g (Lean's corrOK)."""
    if not leaves:
        return np.zeros((0, m), dtype=bool)
    V = np.array(leaves, dtype=np.int64)
    sg = np.where(np.array(neg), -1, 1)
    D = V[:, np.array(lab)] * sg
    Fd = np.fft.fft(D.astype(float), axis=1)
    Ac = np.rint(np.real(np.fft.ifft(np.abs(Fd) ** 2, axis=1))).astype(np.int64)
    tg = np.zeros(m, dtype=np.int64)
    tg[0] += 2 * n
    tg[s % m] -= n
    tg[(-s) % m] -= n
    return Ac != tg


def codeV(vs):
    h = 0
    for x in vs:
        h = h * 31 + (x + 64)
    return h


def setup(row):
    ds = [int(x) for x in row["G"].split("x")]
    v = math.prod(ds)
    k, lam = int(row["k"]), int(row["lam"])
    n = k - lam
    ps = sorted(factor(math.gcd(v, n)))
    if "p" in row:
        ps = [row["p"]]
    if len(ps) != 1:
        return None
    p = ps[0]
    q = max(p ** factor(d).get(p, 0) for d in ds)
    w = 1
    for l in factor(v):
        if l != p and n % l:
            w *= max(l ** factor(d).get(l, 0) for d in ds)
    m = q * w
    if (ds[-1] % m and "form" not in row) or math.gcd(n, w) != 1:
        return None
    b = round(math.log(q, p)) - 1
    return dict(ms=ds, v=v, k=k, lam=lam, n=n, p=p, q=q, w=w, m=m, c=v // m, s=m // p, b=b)


def plan(row, cap=50_000_000, strict=True):
    R = setup(row)
    if R is None:
        return None, "shape"
    m, n, p, s, c = R["m"], R["n"], R["p"], R["s"], R["c"]
    K = kgroup(m, n)
    Kp = [T for T in K if T % p == 1]
    (T1, T2), _ = two_gens(Kp, m)
    L1, L2 = order(T1, m), order(T2, m)
    u = pow(T1 * T2 % m, -1, m)
    fl = p == 2
    R1, NF = classes(m, s, T1, L1, T2, L2, fl)
    B = 2 * c
    certs = []
    total_leaves = 0
    for (r, (b2, n2)) in NF:
        gens = [(T1, r[0], r[1]), (T2, b2, n2)] + ([(1, s, True)] if fl else [])
        reps, lab, neg, dep, par, gi, zw = forest(m, gens)
        try:
            leaves, nodes = search(m, B, n, s, reps, lab, neg, zw, cap)
        except OverflowError:
            return R, "cut"
        total_leaves += len(leaves)
        fails = leaf_fails(m, B, n, s, lab, neg, leaves)
        alive = len(leaves) and not fails.any(axis=1).all()
        if alive and strict:
            return R, "alive"
        # greedy cover of the leaves by failing shifts
        gs = []
        left = np.ones(len(leaves), dtype=bool)
        left &= fails.any(axis=1)
        while left.any():
            cnt = fails[left].sum(axis=0)
            g = int(cnt.argmax())
            gs.append(g)
            left &= ~fails[:, g]
        if not gs:
            gs = [0]
        kk = max(1, -(-nodes // NODECAP))
        certs.append(dict(b1=r[0], n1=r[1], b2=b2, n2=n2, reps=reps, lab=lab, neg=neg, dep=dep,
                          par=par, gi=gi, zw=zw, gs=gs, k=kk, nodes=nodes, leaves=len(leaves)))
    R.update(T1=T1, L1=L1, T2=T2, L2=L2, u=u, R1=R1, certs=certs, leaves=total_leaves)
    return R, "dead"


def lean_bool(b):
    return "true" if b else "false"


def wrap(prefix, items, width=100, indent="  "):
    out, line = [], prefix + "["
    for i, it in enumerate(items):
        tok = it + ("," if i + 1 < len(items) else "]")
        if len(line) + len(tok) + 1 > width:
            out.append(line.rstrip())
            line = indent + tok
        else:
            line += tok if line.endswith("[") else " " + tok
    if not items:
        line += "]"
    out.append(line)
    return "\n".join(out)


def emit_row(rid, R):
    m, c, s, p = R["m"], R["c"], R["s"], R["p"]
    k, lam = R["k"], R["lam"]
    nm = rid.lower()
    nexpr = f"((({k} : ℕ) : ℤ) - {lam}).toNat"
    fl = lean_bool(p == 2)
    G = " × ".join(f"ZMod {d}" for d in R["ms"])
    A = [0] * (len(R["ms"]) - 1) + [1]
    lines = []
    cnames = []
    for j, ct in enumerate(R["certs"]):
        cn = f"{nm}_c{j}"
        cnames.append(cn)
        lines.append(f"/-- {rid}, class {j}: shifts ({ct['b1']}, {lean_bool(ct['n1'])}), "
                     f"({ct['b2']}, {lean_bool(ct['n2'])}); {len(ct['reps'])} orbits, "
                     f"{ct['leaves']} leaves. -/")
        lines.append(f"def {cn} : Cert where")
        lines.append(f"  b₁ := {ct['b1']}")
        lines.append(f"  n₁ := {lean_bool(ct['n1'])}")
        lines.append(f"  b₂ := {ct['b2']}")
        lines.append(f"  n₂ := {lean_bool(ct['n2'])}")
        for key in ("reps", "lab", "dep", "par", "gi", "gs"):
            lines.append(wrap(f"  {key} := ", [str(x) for x in ct[key]], indent="    "))
        lines.append(wrap("  neg := ", [lean_bool(x) for x in ct["neg"]], indent="    "))
        lines.append(wrap("  zw := ", [f"({a}, {b}, {cc})" for a, b, cc in ct["zw"]], indent="    "))
        lines.append(f"  k := {ct['k']}")
        lines.append("")
        args = f"{m} (2 * {c}) {nexpr} {s} {R['T1']} {R['T2']} {fl}"
        lines.append(f"theorem {cn}_orb : OrbOK {m} (gensOf {R['T1']} {R['T2']} {s} {fl} {cn}) "
                     f"{cn}.reps {cn}.lab")
        lines.append(f"    {cn}.neg {cn}.dep {cn}.par {cn}.gi {cn}.zw := by decide +kernel")
        lines.append("")
        for i in range(ct["k"]):
            lines.append(f"theorem {cn}_s{i} : searchD {m} (2 * {c}) {nexpr} {s}")
            lines.append(f"    {cn}.reps {cn}.lab {cn}.neg {cn}.zw {cn}.gs {cn}.k {i} = true :=")
            lines.append(f"  by decide +kernel")
            lines.append("")
        parts = ", ".join(f"{cn}_s{i}" for i in range(ct["k"]))
        lines.append(f"theorem {cn}_ok : CertOK {args} {cn} :=")
        lines.append(f"  ⟨{cn}_orb, by decide, fun i hi => by")
        lines.append(f"    have : i < {ct['k']} := hi")
        lines.append(f"    interval_cases i")
        lines.append(f"    exacts [{parts}]⟩")
        lines.append("")
    R1 = ", ".join(f"({b}, {lean_bool(g)})" for b, g in R["R1"])
    lines.append(f"/-- The classes of {rid}. -/")
    lines.append(wrap(f"def {nm}_cl : List Cert := ", cnames, indent="  "))
    lines.append("")
    lines.append(f"theorem {nm}_certs : ∀ ct ∈ {nm}_cl, CertOK {m} (2 * {c}) {nexpr} {s} "
                 f"{R['T1']} {R['T2']}")
    lines.append(f"    ({p} == 2) ct := by")
    lines.append(f"  intro ct hct")
    lines.append(f"  simp only [{nm}_cl, List.mem_cons, List.not_mem_nil, or_false] at hct")
    lines.append("  rcases hct with " + " | ".join(["rfl"] * len(cnames)))
    lines.append("  exacts [" + ", ".join(f"{cn}_ok" for cn in cnames) + "]")
    lines.append("")
    lines.append(f"/-- {rid}: ZMod {m} (q = {R['q']}, w = {R['w']}, c = {c}, n = {R['n']}), "
                 f"T = {R['T1']}, {R['T2']}; {len(cnames)} classes, {R['leaves']} leaves. -/")
    lines.append(f"theorem {nm}_not_hasSDS : ¬ HasSDS ({G}) {k} {lam} :=")
    lines.append(f"  not_hasSDS_of_chanRow (ms := {R['ms']}) (A := {A}) (P := {A}) (m := {m}) "
                 f"(c := {c})")
    lines.append(f"    (p := {p}) (b := {R['b']}) (w := {R['w']}) (s := {s}) (T₁ := {R['T1']}) "
                 f"(L₁ := {R['L1']})")
    lines.append(f"    (T₂ := {R['T2']}) (L₂ := {R['L2']}) (u := {R['u']})")
    lines.append(wrap("    (R₁ := ", [f"({b}, {lean_bool(g)})" for b, g in R["R1"]], indent="      ")
                 + f") (certs := {nm}_cl)")
    lines.append(f"    (by decide +kernel) {nm}_certs _")
    return "\n".join(lines)


def emit(part, ids, rows):
    OUT.mkdir(parents=True, exist_ok=True)
    body = []
    for rid in ids:
        R, why = plan(rows[rid])
        assert why == "dead", (rid, why)
        body.append(emit_row(rid, R))
    head = f"""module

public import SignedDifferenceSets.ChannelPowSearch

/-!
# Channel search rows at order `p^(b+1)` (C82), part {part:02d}

Tan 2018 Thm 3.4 at channel order `q = p^(b+1)` on a cyclic quotient: the channel difference
`Δ` admits no orbit assignment of the Kronecker multipliers
(`ChannelPowSearch.not_hasSDS_of_chanRow`).
Rows: {", ".join(ids)}. Generated by `solver/chanpowrows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.ChanPowRows

open ChannelPowSearch

set_option maxRecDepth 100000

"""
    text = head + "\n\n".join(body) + "\n\nend SignedDifferenceSets.ChanPowRows\n"
    (OUT / f"Part{part:02d}.lean").write_text(text, encoding="utf-8")


def control(path, k, lam, p=None, form=None):
    """A stored set: its plan with all classes, and the class holding its Delta (translated)."""
    lines = open(path, encoding="utf-8").read().split("\n")
    head = lines[0].split()
    ds = [int(x) for x in head[0][1:].split("xC")]
    row = dict(G="x".join(map(str, ds)), k=str(k), lam=str(lam))
    if p:
        row["p"] = p
    if form:
        row["form"] = form
    R, why = plan(row, strict=False)
    m, s = R["m"], R["s"]
    F = [0] * m
    for ln in lines[1:]:
        f = ln.split()
        if not f:
            continue
        xs = [int(z) for z in f[:-1]]
        A = form or [0] * (len(xs) - 1) + [1]
        F[sum(a * z for a, z in zip(A, xs)) % m] += 1 if f[-1] == "+" else -1
    D = [F[(x + s) % m] - F[x] for x in range(m)]
    for j, ct in enumerate(R["certs"]):
        for e in range(m):
            De = [D[(x + e) % m] for x in range(m)]
            vs = [De[r] for r in ct["reps"]]
            if all(De[x] == (-1 if ct["neg"][x] else 1) * vs[ct["lab"][x]] for x in range(m)):
                return R, j, e
    return R, None, None


def cert_def(cn, ct, note):
    lines = [f"/-- {note} -/", f"def {cn} : Cert where"]
    for key in ("b1", "n1", "b2", "n2"):
        v = ct[key]
        lines.append(f"  {key[0]}{'₁' if key[1] == '1' else '₂'} := "
                     + (lean_bool(v) if isinstance(v, bool) else str(v)))
    for key in ("reps", "lab", "dep", "par", "gi", "gs"):
        lines.append(wrap(f"  {key} := ", [str(x) for x in ct[key]], indent="    "))
    lines.append(wrap("  neg := ", [lean_bool(x) for x in ct["neg"]], indent="    "))
    lines.append(wrap("  zw := ", [f"({a}, {b}, {c})" for a, b, c in ct["zw"]], indent="    "))
    lines.append(f"  k := {ct['k']}")
    return lines


CONTROLS = [("O130", "objects/O130.txt", 50, 14, None, None, [4, 20], [0, 1], [0, 1]),
            ("O215", "objects/O215.txt", 40, 4, None, None, [2, 80], [0, 1], [0, 1]),
            ("CW52", "scratch/w19/tanpk/CW52.txt", 36, 0, None, [13, 40], [4, 13], [13, 40],
             [1, 10])]


def emit_tests(rows):
    out = []
    for name, path, k, lam, p, form, ms, A, P in CONTROLS:
        R, j, e = control(ROOT / path, k, lam, p, form)
        assert j is not None, name
        m, c, s = R["m"], R["c"], R["s"]
        nexpr = f"((({k} : ℕ) : ℤ) - {lam}).toNat"
        cn = f"{name.lower()}_c{j}"
        ct = dict(R["certs"][j])
        out += cert_def(cn, ct, f"`{name}` on `ZMod {m}`: the class holding its `Δ` (translate {e}).")
        out.append("")
        out.append(f"example : OrbOK {m} (gensOf {R['T1']} {R['T2']} {s} true {cn}) {cn}.reps "
                   f"{cn}.lab {cn}.neg")
        out.append(f"    {cn}.dep {cn}.par {cn}.gi {cn}.zw := by decide +kernel")
        out.append("")
        out.append(f"/-- `{name}` is not killed: its class search fails. -/")
        out.append(f"example : searchD {m} (2 * {c}) {nexpr} {s} {cn}.reps {cn}.lab")
        out.append(f"    {cn}.neg {cn}.zw {cn}.gs 1 0 = false := by decide +kernel")
        out.append("")
        cls = [f"{name.lower()}_c{i}" for i in range(len(R["certs"]))]
        for i, ct2 in enumerate(R["certs"]):
            if i != j:
                out += cert_def(cls[i], ct2, f"`{name}`, class {i}.")
                out.append("")
        G = " × ".join(f"ZMod {d}" for d in ms)
        R1 = [f"({b}, {lean_bool(g)})" for b, g in R["R1"]]
        args = (f"{ms} {A} {P} {m} {c} {k} {lam} {R['p']} {R['b']} {R['w']} {s} {R['T1']} "
                f"{R['L1']} {R['T2']} {R['L2']} {R['u']}")
        out.append(f"/-- `{name}` meets the row bookkeeping; only the search fails. -/")
        out.append(f"example : ChanRow {args}")
        out.append(wrap("    ", R1, indent="      ") + " " + wrap("", cls, indent="      ")
                   + " := by")
        out.append("  decide +kernel")
        out.append("")
        if len(cls) > 1:
            out.append(f"/-- A class dropped: the cover fails. -/")
            out.append(f"example : ¬ ChanRow {args}")
            out.append(wrap("    ", R1, indent="      ") + " " + wrap("", cls[1:], indent="      ")
                       + " := by")
            out.append("  decide +kernel")
            out.append("")
        bad = next(T for T in range(2, m) if math.gcd(T, m) == 1 and not kron_ok(m, T, k - lam)
                   and T * s % m == s % m)
        out.append(f"/-- A unit outside the Kronecker group ({bad}) is refused. -/")
        old_ = ' %d %d ' % (R['T1'], R['L1'])
        badargs = args.replace(old_, ' %d %d ' % (bad, R['L1']), 1)
        out.append(f"example : ¬ ChanRow {badargs}")
        out.append(wrap("    ", R1, indent="      ") + " " + wrap("", cls, indent="      ")
                   + " := by")
        out.append("  decide +kernel")
        out.append("")
        if name == "O130":
            neg = list(ct["neg"])
            x = next(i for i in range(m) if ct["dep"][i] > 0)
            neg[x] = not neg[x]
            out.append(f"/-- One sign of the forest flipped: refused. -/")
            out.append(f"example : ¬ OrbOK {m} (gensOf {R['T1']} {R['T2']} {s} true {cn}) {cn}.reps "
                       f"{cn}.lab")
            out.append(wrap("    ", [lean_bool(z) for z in neg], indent="      "))
            out.append(f"    {cn}.dep {cn}.par {cn}.gi {cn}.zw := by decide +kernel")
            out.append("")
    head = """module

public import SignedDifferenceSets.ChannelPowSearch

/-!
# Tests for `ChannelPowSearch`

Stored sets with `p = 2`: `O130` (`C4 × C20`), `O215` (`C2 × C80`) and R80's CW(52, 36) on
`Z4 × Z13`. Each meets the row bookkeeping (`ChanRow`: map, Kronecker units, cover) and its
channel difference lies in a certified class whose search fails, so it is not killed. Broken
inputs are refused: a class dropped from the cover, a unit outside the Kronecker group, a flipped
sign in the orbit forest. Generated by `solver/chanpowrows.py --tests`.
-/

@[expose] public section

namespace SignedDifferenceSets.ChannelPowSearch.Tests

set_option maxRecDepth 100000

"""
    path = ROOT / "lean" / "SignedDifferenceSets" / "Tests" / "ChannelPowSearch.lean"
    path.write_text(head + "\n".join(out) + "\nend SignedDifferenceSets.ChannelPowSearch.Tests\n",
                    encoding="utf-8")


if __name__ == "__main__":
    rows = {r["id"]: r for r in csv.DictReader(open(ROWS, encoding="utf-8"), delimiter="\t")}
    a = sys.argv[1:]
    if a[0] == "--probe":
        for rid in a[1:]:
            R, why = plan(rows[rid])
            info = "" if R is None or why != "dead" else (
                f"m={R['m']} T={R['T1']},{R['T2']} classes={len(R['certs'])} leaves={R['leaves']} "
                f"nodes={sum(c['nodes'] for c in R['certs'])} k={[c['k'] for c in R['certs']]}")
            print(rid, why, info, flush=True)
    elif a[0] == "--tests":
        emit_tests(rows)
    elif a[0] == "--emit":
        emit(int(a[1]), a[2:], rows)
