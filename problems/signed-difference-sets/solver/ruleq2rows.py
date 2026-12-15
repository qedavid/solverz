"""Lean row theorems for Rule Q2, the two-level count (R88 Finding 7; `RuleQ2.lean`).

On top of Rule Q with signs (`ruleqsignrows.py`'s certificate for P = <g>): phi = the last factor mod
r (r | last factor, g in ker phi). The coset orbits are grouped by the labels (number mod r) of their
members; each group's labels must hold equally many members of each orbit and the groups' labels
partition range(r). Z = phi's contraction is constant on each group: every tuple (z per group) with
|z| <= c = v / r, sum L z = s, sum L z^2 = k + lam (c - 1) (`zEnum`) and C3 at every shift (`corrOK`)
must make the masked bit DP (`q2Run`) miss (A, B, T). Widths: the first of (B+1, T+1), (2(B+1), T+1),
(B+1, 2(T+1)), (2(B+1), 2(T+1)) that kills; r: the first prime r | last factor with g % r == 0 that
kills. P from R88's `q2-q2new.tsv` / `q2-list.tsv`.

`ruleq2rows.py count <ids>`: per row r, groups, Z counts, widths, DP bits and verdict.
`ruleq2rows.py write <ids> <part>`: rows into lean/SignedDifferenceSets/RuleQ2Rows/Part<NN>.lean (never
overwrites), settle lines on stdout. `ruleq2rows.py broken <id>`: a certificate with one member's
label moved to another group (the kernel must refuse it). Standard library only; Lean rechecks.
"""
import ast
import math
import sys
import time

from indexqrows import OPEN, ROOT, WIDTH, group, is_prime, lean_list, parse, table, wrap
from ruleqrows import RAM
from ruleqsignrows import allowed, box, certificate, enc, lean_os, sqd

R88 = ROOT / "scratch" / "refuter" / "r4q"
FOLDER = "RuleQ2Rows"


def p_of():
    """id -> (generator coordinates, phi) from R88's Q2 lists (the killing line)."""
    out = {}
    for fn in ("q2-q2new.tsv", "q2-list.tsv"):
        for ln in open(R88 / fn, encoding="utf-8"):
            f = ln.rstrip("\n").split("\t")
            if len(f) < 5 or "'cap'" in f[4]:
                continue
            t = ast.literal_eval(f[4])[-1]
            out[f[0]] = (tuple(t[0]), tuple(t[1]))
    return out


def rep(x, w, n):
    out = 0
    for i in range(n):
        out |= x << (i * w)
    return out


def mask(A, B, T, Wb, Wt, c):
    seg = (1 << (T + 1)) - 1
    if c >= 0:
        return rep(seg, (Wb + 1) * Wt, B + 1) << (c * Wb * Wt)
    return rep(seg, (Wb + 1) * Wt, A + 1) << (-c * Wt)


STEPS = [0]


def cands(c, L, rq):
    """As Lean's `zCands` (d = 0, 1, ... while L d^2 <= rq)."""
    out = []
    for d in range(c + 1):
        STEPS[0] += 1
        if L * d * d > rq:
            break
        out += [0] if d == 0 else [d, -d]
    return out


def zenum(c, Ls, rs, rq):
    """As Lean's `zEnum` (rq >= 0, Nat subtraction never underflows on visited nodes)."""
    STEPS[0] += 1
    if not Ls:
        return [[]] if rs == 0 and rq == 0 else []
    L = Ls[0]
    if len(Ls) == 1:
        if L > 0 and rs % L == 0 and abs(rs // L) <= c and L * (rs // L) ** 2 == rq:
            return [[rs // L]]
        return []
    if rs * rs > sum(Ls) * rq:
        return []
    out = []
    for z in cands(c, L, rq):
        out += [[z] + t for t in zenum(c, Ls[1:], rs - L * z, rq - L * z * z)]
    return out


def corr_ok(r, cl, betas, zs):
    zv = [0] * r
    for b, z in zip(betas, zs):
        for j in b:
            zv[j] = z
    return all(sum(zv[j] * zv[(j + h) % r] for j in range(r)) == cl for h in range(1, r))


def run(gs, zs, A, B, T, Wb, Wt):
    """As Lean's `q2Run` from 1, the bit of (A, B, T)."""
    bx, S, c = box(A, B, T, Wb, Wt), 1, 0
    for (beta, os_), z in zip(gs, zs):
        for o in os_:
            mu = len(o[2])
            acc = 0
            for a, b in allowed([len(x) for x in o[1]]):
                if mu * a <= A and mu * b <= B and mu * sqd(a, b) <= T:
                    acc |= S << enc(Wb, Wt, mu * a, mu * b, mu * sqd(a, b))
            S = acc & bx
        c += len(beta) * z
        S &= mask(A, B, T, Wb, Wt, c)
    return (S >> enc(Wb, Wt, A, B, T)) & 1


def groups(os_, r):
    """The orbits grouped by their members' labels, or None if a group is unbalanced."""
    gs = {}
    for o in os_:
        labs = [y[0] % r for y in o[2]]
        beta = tuple(sorted(set(labs)))
        if any(labs.count(j) * len(beta) != len(labs) for j in beta):
            return None
        gs.setdefault(beta, []).append(o)
    if sorted(j for b in gs for j in b) != list(range(r)):
        return None
    return [(list(b), os_) for b, os_ in gs.items()]


def q2(key, gc, nid):
    """(certificate, r, gs, Wb, Wt, #Z, #Z after corrOK) of the first killing (r, widths), else None."""
    v, k, lam, ms = parse(key)
    cert = certificate(key, len_of(gc, ms), gc, nid)
    ms, k, lam, us, g, m, os_, s, A, B, T = cert[:11]
    for r in [d for d in range(2, ms[-1] + 1) if ms[-1] % d == 0 and is_prime(d)]:
        if g % r:
            continue
        gs = groups(os_, r)
        if gs is None:
            continue
        c = v // r
        STEPS[0] = 0
        zs_all = zenum(c, [len(b) for b, _ in gs], s, k + lam * (c - 1))
        steps = STEPS[0]
        good = [zs for zs in zs_all if corr_ok(r, lam * c, [b for b, _ in gs], zs)]
        for Wb, Wt in ((B + 1, T + 1), (2 * (B + 1), T + 1), (B + 1, 2 * (T + 1)),
                       (2 * (B + 1), 2 * (T + 1))):
            if not any(run(gs, zs, A, B, T, Wb, Wt) for zs in good):
                return cert, r, gs, Wb, Wt, len(zs_all), len(good), steps
    return None


def len_of(gc, ms):
    """The order of the element with coordinates gc."""
    return math.lcm(*[d // math.gcd(a, d) for a, d in zip(gc, ms)])


# zEnum steps or (Z with C3) x DP bits above which zCheck is split by the first group's value
SPLIT_STEPS, SPLIT_WORK = 8000, 4 * 10 ** 7


def split(res):
    cert, r, gs, Wb, Wt, nz, ng, steps = res
    return len(gs) >= 2 and (steps > SPLIT_STEPS or ng * (cert[8] + 1) * Wb * Wt > SPLIT_WORK)


def zname(z):
    return f"p{z}" if z > 0 else (f"m{-z}" if z < 0 else "0")


def paren(x):
    return f"({x})" if x < 0 else str(x)


def theorem_split(nid, res, pieces=False):
    """Data defs, one `zCheckAt` theorem per first value, and the row theorem."""
    cert, r, gs, Wb, Wt, nz, ng, steps = res
    ms, k, lam, us, g, m, os_, s, A, B, T = cert[:11]
    v = math.prod(ms)
    c = v // r
    nl = nid.lower()
    out = []
    names = [f"{nl}G0", f"{nl}G1", f"{nl}Gr"]
    for i, name in enumerate(names[:2]):
        b, o = gs[i]
        item = f"({lean_list(b)}, [" + ", ".join(lean_os(o)) + "])"
        out.append(f"/-- {nid}: group {i}. -/\n"
                   f"def {name} : List ℕ × List Orbit :=\n" + wrap(item.split(", "), "  ", 4) + "\n")
    items = ", ".join(f"({lean_list(b)}, [" + ", ".join(lean_os(o)) + "])" for b, o in gs[2:])
    out.append(f"/-- {nid}: the groups after the first two. -/\n"
               f"def {names[2]} : List (List ℕ × List Orbit) :=\n"
               + (wrap(items.split(", "), "  [", 4) + "]\n" if items else "  []\n"))
    gsx = f"({names[0]} :: {names[1]} :: {names[2]})"
    zs = cands(c, len(gs[0][0]), k + lam * (c - 1))
    for z in zs:
        out.append(f"theorem {nl}_z_{zname(z)} :\n"
                   f"    zCheckAt {c} {r} {k} {paren(lam)} {gsx} {paren(s)} {A} {B} {T} {Wb} {Wt}\n"
                   f"      {paren(z)} = true := by\n"
                   f"  decide +kernel\n")
    head = (f"  not_hasSDS_of_q2Split (ms := {lean_list(ms)})\n" if nid not in RAM else
            f"  not_hasSDS_of_q2RamSplit (ms := {lean_list(ms)}) (p := {RAM[nid]}) "
            f"(m' := {v // RAM[nid]})\n")
    steps_ = [f"refine List.forall_mem_cons.2 ⟨{nl}_z_{zname(z)}, ?_⟩" for z in zs]
    steps_ += ["exact List.forall_mem_nil _"]
    proof = "".join(f"\n        {x}" for x in steps_)
    out.append(f"/-- {nid}: n = {k - lam}, |P| = {m}, r = {r}, {len(gs)} groups, {len(os_)} coset "
               f"orbits, s = {s}:\n{nz} Z of the right sums, {ng} with C3; the DP misses "
               f"({A}, {B}, {T}) for each\n(split by the first group's value). -/\n"
               f"theorem {nl}_not_hasSDS : ¬ HasSDS ({group(ms)}) {k} {paren(lam)} :=\n" + head
               + wrap([str(t) for t in us], "    (us := [", 6) + "])\n"
               f"    (g := {g}) (m := {m}) (r := {r}) (s := {s}) (A := {A}) (B := {B}) (T := {T})\n"
               f"    (Wb := {Wb}) (Wt := {Wt}) (g0 := {names[0]}) (g1 := {names[1]})\n"
               f"    (gs := {names[2]}) (by decide +kernel)\n"
               + wrap([str(z) for z in zs], "    (forall_mem_of_eq (l' := [", 6) + "])\n"
               + "      (by decide +kernel)\n"
               + "      (by" + proof + ")) _\n")
    return out if pieces else "\n".join(out)


def module_text(mod, doc, imports, body):
    text = ("module\n\n" + "".join(f"public import SignedDifferenceSets.{i}\n" for i in imports)
            + f"\n/-!\n# {doc}\n-/\n\n@[expose] public section\n\n-- one kernel check at a time\n"
            "set_option Elab.async false\n\n"
            f"namespace SignedDifferenceSets.{FOLDER}\n\nopen RuleQ\n\n" + "\n".join(body)
            + f"\nend SignedDifferenceSets.{FOLDER}\n")
    bad = [ln for ln in text.splitlines() if len(ln) > WIDTH]
    assert not bad, bad[:2]
    return text


def z0_costs(res):
    """Per first value: zEnum steps of the rest plus (Z with C3) x DP bits / 100 (kernel work)."""
    cert, r, gs, Wb, Wt, nz, ng, steps = res
    ms, k, lam, us, g, m, os_, s, A, B, T = cert[:11]
    c = math.prod(ms) // r
    L0, Q = len(gs[0][0]), k + lam * (c - 1)
    out = []
    for z in cands(c, L0, Q):
        STEPS[0] = 0
        zs = zenum(c, [len(b) for b, _ in gs[1:]], s - L0 * z, Q - L0 * z * z)
        good = [t for t in zs if corr_ok(r, lam * c, [b for b, _ in gs], [z] + t)]
        out.append(STEPS[0] + len(good) * (A + 1) * Wb * Wt // 100)
    return out


def z1_items(nid, res, z0):
    """For a heavy first value z0: (lemma text, cost) per second value z1, and the z0 lemma
    combining them (`zCheckAt_of_zCheckAt2`)."""
    cert, r, gs, Wb, Wt, nz, ng, steps = res
    ms, k, lam, us, g, m, os_, s_, A, B, T = cert[:11]
    c = math.prod(ms) // r
    nl = nid.lower()
    L0, L1, Q = len(gs[0][0]), len(gs[1][0]), k + lam * (c - 1)
    gsx = f"({nl}G0 :: {nl}G1 :: {nl}Gr)"
    rq1 = Q - L0 * z0 * z0
    z1s = cands(c, L1, rq1)
    items = []
    for z1 in z1s:
        STEPS[0] = 0
        zs = zenum(c, [len(b) for b, _ in gs[2:]], s_ - L0 * z0 - L1 * z1, rq1 - L1 * z1 * z1)
        good = [t for t in zs if corr_ok(r, lam * c, [b for b, _ in gs], [z0, z1] + t)]
        text = (f"theorem {nl}_z_{zname(z0)}_{zname(z1)} :\n"
                f"    zCheckAt2 {c} {r} {k} {paren(lam)} {gsx} {paren(s_)} {A} {B} {T} {Wb} {Wt}\n"
                f"      {paren(z0)} {paren(z1)} = true := by\n  decide +kernel\n")
        items.append((text, STEPS[0] + len(good) * (A + 1) * Wb * Wt // 100))
    steps_ = [f"refine List.forall_mem_cons.2 ⟨{nl}_z_{zname(z0)}_{zname(z1)}, ?_⟩" for z1 in z1s]
    steps_ += ["exact List.forall_mem_nil _"]
    combine = (f"theorem {nl}_z_{zname(z0)} :\n"
               f"    zCheckAt {c} {r} {k} {paren(lam)} {gsx} {paren(s_)} {A} {B} {T} {Wb} {Wt}\n"
               f"      {paren(z0)} = true :=\n"
               f"  zCheckAt_of_zCheckAt2\n"
               + wrap([str(z) for z in z1s], "    (forall_mem_of_eq (l' := [", 6) + "])\n"
               + "      (by decide +kernel)\n      (by"
               + "".join(f"\n        {x}" for x in steps_) + "))\n")
    return items, combine


def write_modules(nid, res, part, budget):
    """One row over several modules: Part<NN>/Data (the groups), Part<NN>/S<ii> (the zCheckAt
    theorems, chunked by `z0_costs` up to `budget` each, each module a fresh Lean process),
    Part<NN> (the row theorem)."""
    out = theorem_split(nid, res, pieces=True)
    defs, lemmas, row = out[:3], out[3:-1], out[-1]
    costs = z0_costs(res)
    assert len(costs) == len(lemmas)
    cert, r, gs = res[0], res[1], res[2]
    c = math.prod(cert[0]) // r
    z0s = cands(c, len(gs[0][0]), cert[1] + cert[2] * (c - 1))
    items, combines = [], []
    for z0, lem, cst in zip(z0s, lemmas, costs):
        if cst > budget and len(gs) >= 3:
            sub, comb = z1_items(nid, res, z0)
            items += sub
            combines.append(comb)
        else:
            items.append((lem, cst))
    groups_, cur, tot = [], [], 0
    for lem, cst in items:
        if cur and tot + cst > budget:
            groups_.append(cur)
            cur, tot = [], 0
        cur.append(lem)
        tot += cst
    groups_.append(cur)
    base = ROOT / "lean" / "SignedDifferenceSets" / FOLDER
    top = base / f"Part{part:02d}.lean"
    assert not top.exists(), top
    (base / f"Part{part:02d}").mkdir(parents=True, exist_ok=True)
    mod = f"{FOLDER}.Part{part:02d}"
    (base / f"Part{part:02d}" / "Data.lean").write_text(module_text(
        mod + ".Data", f"{nid} for Rule Q2 (R88): the certificate's groups", ["RuleQ2"], defs),
        encoding="utf-8", newline="\n")
    subs = []
    for i, chunk in enumerate(groups_):
        name = f"S{i + 1:02d}"
        subs.append(f"{mod}.{name}")
        (base / f"Part{part:02d}" / f"{name}.lean").write_text(module_text(
            subs[-1], f"{nid} for Rule Q2 (R88): `zCheckAt` for first values, chunk {i + 1}",
            [mod + ".Data"], chunk), encoding="utf-8", newline="\n")
    top.write_text(module_text(mod, f"Row killed by Rule Q2, the two-level count (R88), part "
                               f"{part:02d}\n\n{nid}, split by the first group's value over "
                               f"`Part{part:02d}/S*` (generated by `solver/ruleq2rows.py`).",
                               subs, combines + [row]), encoding="utf-8", newline="\n")
    return subs


def theorem(nid, res):
    if split(res):
        return theorem_split(nid, res)
    cert, r, gs, Wb, Wt, nz, ng, steps = res
    ms, k, lam, us, g, m, os_, s, A, B, T = cert[:11]
    lam_s = f"({lam})" if lam < 0 else str(lam)
    items = ", ".join(f"({lean_list(b)}, [" + ", ".join(lean_os(o)) + "])" for b, o in gs)
    head = (f"  not_hasSDS_of_q2Row (ms := {lean_list(ms)})\n" if nid not in RAM else
            f"  not_hasSDS_of_q2RamRow (ms := {lean_list(ms)}) (p := {RAM[nid]}) "
            f"(m' := {math.prod(ms) // RAM[nid]})\n")
    return (f"/-- {nid}: n = {k - lam}, |P| = {m}, r = {r}, {len(gs)} groups, {len(os_)} coset "
            f"orbits, s = {s}:\n{nz} Z of the right sums, {ng} with C3; the DP misses "
            f"({A}, {B}, {T}) for each. -/\n"
            f"theorem {nid.lower()}_not_hasSDS : ¬ HasSDS ({group(ms)}) {k} {lam_s} :=\n" + head
            + wrap([str(t) for t in us], "    (us := [", 6) + "])\n"
            f"    (g := {g}) (m := {m}) (r := {r}) (s := {s}) (A := {A}) (B := {B}) (T := {T})\n"
            f"    (Wb := {Wb}) (Wt := {Wt})\n"
            + wrap(items.split(", "), "    (gs := [", 6) + "])\n"
            f"    (by decide +kernel) _\n")


def main():
    rows = table()
    cmd, ids = sys.argv[1], sys.argv[2].split(",")
    ps = p_of()
    if cmd == "count":
        for nid in ids:
            t0 = time.time()
            gc, phi = ps[nid]
            assert list(phi) == [0] * (len(phi) - 1) + [1], nid
            res = q2(rows[nid]["key"], gc, nid)
            if res is None:
                print(nid, "hit", f"{time.time() - t0:.1f}s", sep="\t", flush=True)
                continue
            cert, r, gs, Wb, Wt, nz, ng, steps = res
            print(nid, cert[5], r, [len(b) for b, _ in gs], len(cert[6]), nz, ng, Wb, Wt,
                  (cert[8] + 1) * Wb * Wt, steps, "split" if split(res) else "one", "KILL",
                  f"{time.time() - t0:.1f}s", sep="\t", flush=True)
        return
    if cmd == "broken":
        nid = ids[0]
        gc, _ = ps[nid]
        cert, r, gs, Wb, Wt, nz, ng, steps = q2(rows[nid]["key"], gc, nid)
        # move the first orbit of group 0 into group 1: its labels leave its group's block
        o = gs[0][1].pop(0)
        gs[1][1].insert(0, o)
        print(theorem(nid, (cert, r, gs, Wb, Wt, nz, ng, 0)))
        return
    if cmd == "writemods":
        nid, part, budget = ids[0], int(sys.argv[3]), int(sys.argv[4])
        r = rows[nid]
        res = q2(r["key"], ps[nid][0], nid)
        assert r["status"] == OPEN and res and split(res), nid
        for m in write_modules(nid, res, part, budget):
            print(m, file=sys.stderr)
        print(f"{nid}	none	Rule Q2 (two-level count), R88 (RuleQ2, {FOLDER}/Part{part:02d})	"
              f"SignedDifferenceSets.{FOLDER}.{nid.lower()}_not_hasSDS")
        return
    part = int(sys.argv[3])
    out = ROOT / "lean" / "SignedDifferenceSets" / FOLDER / f"Part{part:02d}.lean"
    if out.exists():
        raise SystemExit(f"{out} exists")
    body = []
    for nid in ids:
        r = rows[nid]
        gc, _ = ps[nid]
        res = q2(r["key"], gc, nid)
        assert r["status"] == OPEN and res, nid
        body.append(theorem(nid, res))
        print(f"{nid}\tnone\tRule Q2 (two-level count), R88 (RuleQ2, {FOLDER}/Part{part:02d})\t"
              f"SignedDifferenceSets.{FOLDER}.{nid.lower()}_not_hasSDS")
    imp = "RuleQ2"
    head = (f"module\n\npublic import SignedDifferenceSets.{imp}\n\n/-!\n"
            f"# Rows killed by Rule Q2, the two-level count (R88), part {part:02d}\n\n"
            + wrap(ids, f"{len(ids)} open rows (", 0) + "):\nthe coset orbits of `P = ⟨g⟩` grouped by "
            "the blocks of `G → ZMod r`; for every `Z` of C3\nthe masked bit DP misses "
            "`(A, B, n + m λ)`; `not_hasSDS_of_q2Row` / `not_hasSDS_of_q2Split`\n"
            "(generated by `solver/ruleq2rows.py`).\n-/\n\n"
            "@[expose] public section\n\n-- one kernel check at a time\nset_option Elab.async false\n\n"
            f"namespace SignedDifferenceSets.{FOLDER}\n\nopen RuleQ\n\n")
    out.parent.mkdir(parents=True, exist_ok=True)
    text = head + "\n".join(body) + f"\nend SignedDifferenceSets.{FOLDER}\n"
    bad = [i for i, ln in enumerate(text.splitlines()) if len(ln) > WIDTH]
    assert not bad, [text.splitlines()[i][:200] for i in bad]
    out.write_text(text, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
