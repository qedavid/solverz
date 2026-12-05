"""Lean rows for the real level on a C2^3 x V quotient (G2 round 3, R87): the contraction X0 and the seven twists by
three coordinate characters of U and their sums, each a signed translate of a list entry (C10;
`exists_translate_fixed_twist`), must meet `full8` (sum_tau (-1)^(tau.e) X_tau = 8 * coset sums of Phi) at every point.

`klein3rows.py check <id> ...`: lists and the join (`join3`, the same search as Lean) for each row, with costs.
`klein3rows.py write <part> <id> ... [--chunk N]`: lean/SignedDifferenceSets/Klein3Rows/Part<part>.lean and settle lines to
scratch/w19/r87/klein3-<part>.tsv. Standard library only; Lean rechecks everything.
"""
import math
import sys

import kleinjoinrows as kj
from a7rows import cost, lean_int, lean_list, wrap
from joinrows import add_idx, leaves, vec
from a7rows import Search

ROOT = kj.ROOT
FOLDER = "Klein3Rows"
NL = chr(10)


def full_pt(C, a, b, c, d):
    return kj.full_pt(C, a, b, c, d)


def full8(C, x):
    for e in range(8):
        S = sum(x[t] * (-1) ** bin(t & e).count("1") for t in range(8))
        if S % 8 or not -8 * C <= S <= 8 * C:
            return False
    return True


def key(a):
    return tuple(x % 4 for x in a)


def need(e, a, b):
    return tuple((-(x + y + z)) % 4 for x, y, z in zip(e, a, b))


def join3(c, E0, A):
    """`join3O` over all of A: (True if no choice, number of `kl` tests, per-a1 costs)."""
    Bk = {}
    for a in A:
        Bk.setdefault(key(a), []).append(a)
    kl = lambda a, b, cc, d: all(full_pt(2 * c, *w) for w in zip(a, b, cc, d))
    ops, per = 0, []
    for a1 in A:
        o1 = 0
        for a2 in A:
            for a3 in Bk.get(need(E0, a1, a2), []):
                o1 += 1
                if not kl(E0, a1, a2, a3):
                    continue
                for a4 in A:
                    for a5 in Bk.get(need(E0, a1, a4), []):
                        o1 += 1
                        if not kl(E0, a1, a4, a5):
                            continue
                        for a6 in Bk.get(need(E0, a2, a4), []):
                            o1 += 1
                            if not kl(E0, a2, a4, a6):
                                continue
                            for a7 in Bk.get(need(E0, a3, a4), []):
                                o1 += 1
                                if not kl(E0, a3, a4, a7):
                                    continue
                                if all(full8(c, w) for w in zip(E0, a1, a2, a3, a4, a5, a6, a7)):
                                    return False, ops + o1, per, Bk
        per.append(o1 + len(A))
        ops += o1 + len(A)
    return True, ops, per, Bk


def row_data(R, nid):
    v, k, lam, ms = R[nid]
    n = k - lam
    m = math.isqrt(n // 4)
    assert 4 * m * m == n
    p = min(d for d in range(2, m + 1) if m % d == 0)
    ds = [a // (a & -a) for a in ms]
    U = v // math.prod(ds)
    ev = [i for i, a in enumerate(ms) if a % 2 == 0]
    assert len(ev) >= 3 and U % 8 == 0 and lam >= 0 and math.gcd(math.prod(ds), n) == 1
    s = math.isqrt(k + lam * (v - 1))
    assert s * s == k + lam * (v - 1)
    unit = lambda a: [1 if t == a else 0 for t in range(len(ms))]
    us = lambda a: [ds[a] if t == a else 0 for t in range(len(ms))]
    # t must be a power of every prime of n on V (`CosetRow`); the least prime of m alone is not (N18641, N58697).
    return dict(nid=nid, v=v, k=k, lam=lam, n=n, m=m, ms=ms, ds=ds, c=U // 8, C8=U, t=kj.multiplier(ds, n, p), s=s,
                s2=2 * m, as_=[unit(i) for i in ev[:3]], us=[us(i) for i in ev[:3]])


def is_prime_td(p):
    """Lean's `IsPrimeTD`."""
    return p >= 2 and all(p % d for d in range(2, p))


def coset_row(ms, ds, C, k, lam, t, s):
    """Lean's `CosetRow ms ds C k lam t s` (CosetSearch.lean), clause by clause."""
    n, P = k - lam, math.prod(ds)
    nn = max(n, 0)
    return (len(ds) == len(ms) and all(m % d == 0 for d, m in zip(ds, ms)) and math.prod(ms) == C * P and n > 0
            and math.gcd(P, nn) == 1 and math.gcd(t, P) == 1
            and all(any(all(t % d == pow(p, f, d) for d in ds) for f in range(P))
                    for p in range(2, nn + 1) if nn % p == 0 and is_prime_td(p))
            and s * s == k + lam * (math.prod(ms) - 1))


def hyps(g):
    """The decidable hypotheses of `not_hasSDS_of_klein3Row` that fail for row `g` (empty: the certificate's row
    data is right; the lists and the join are `check`'s)."""
    ms, ds = g["ms"], g["ds"]
    bad = []
    if not (len(ds) == len(ms) and all(m % d == 0 for d, m in zip(ds, ms))):
        bad.append("hdv")
    for i, (a, u) in enumerate(zip(g["as_"], g["us"]), 1):
        if any(x * m % 2 for x, m in zip(a, ms)):
            bad.append(f"hF{i}")
        if any(x % d for x, d in zip(u, ds)):
            bad.append(f"hu{i}")
        for j, b in enumerate(g["as_"], 1):
            if sum(x * y for x, y in zip(b, u)) % 2 != (i == j):
                bad.append(f"h{j}{i}")
    if g["n"] != g["k"] - g["lam"]:
        bad.append("hn")
    if g["lam"] < 0:
        bad.append("hlam")
    if not coset_row(ms, ds, g["C8"], g["k"], g["lam"], g["t"], g["s"]):
        bad.append("hrow")
    if not coset_row(ms, ds, g["C8"], g["n"], 0, g["t"], g["s2"]):
        bad.append("hrow2")
    return bad


def check(R, nid):
    g = row_data(R, nid)
    S0 = Search(g["ds"], g["C8"], g["k"], g["lam"], g["t"], g["s"])
    S1 = Search(g["ds"], g["C8"], g["n"], 0, g["t"], g["s2"])
    L0, L1 = leaves(S0), leaves(S1)
    VL0 = [vec(g["ds"], g["t"], g["C8"], u) for u in L0]
    VL1 = [vec(g["ds"], g["t"], g["C8"], u) for u in L1]
    v, add = math.prod(g["ds"]), add_idx(g["ds"])
    A = [[tau * E[add(y, gm)] for y in range(v)] for E in VL1 for gm in range(v) for tau in (1, -1)]
    res = [join3(g["c"], E0, A) for E0 in VL0]
    g.update(L0=L0, L1=L1, VL0=VL0, VL1=VL1, A=A, S0=S0, S1=S1, killed=all(r[0] for r in res),
             ops=[r[1] for r in res], per=[r[2] for r in res], Bk=res[0][3] if res else {})
    return g


CHUNK = 3000  # join tests per declaration of the join (Parts 01-10); `--chunk` lowers it: the kernel's memory per
# declaration grows with v and the buckets (N37218, 2,760 tests on Z23: over 7.5 GB)


def jproof(name, i, g, chunk=CHUNK):
    per = g["per"][i]
    cuts, acc = [0], 0
    for j, t in enumerate(per):
        if acc + t > chunk and j > cuts[-1]:
            cuts.append(j)
            acc = 0
        acc += t
    cuts.append(len(per))
    c = g["c"]
    v = math.prod(g["ds"])
    args = f"{c} {v} {name}V0_{i}"
    tail = f"{name}A {name}B"
    out = []
    for k, (a, b) in enumerate(zip(cuts, cuts[1:])):
        out.append(f"theorem {name}_jc{i}_{k} :\n    join3O {args} (({name}A.drop {a}).take {b - a}) {tail} ="
                   f" true := by\n  decide +kernel\n\n")
    out.append(f"theorem {name}_jz{i} : join3O {args} ({name}A.drop {len(per)}) {tail} = true := by\n"
               f"  decide +kernel\n\n")
    proof = f"{name}_jz{i}"
    for k in reversed(range(len(cuts) - 1)):
        proof = f"(join3O_drop_step {name}_jc{i}_{k}\n      {proof})"
    out.append(f"theorem {name}_j{i} :" + NL + f"    join3Grp {lean_list(g['ds'])} (({c} : ℕ) : ℤ) {name}V0_{i} {name}A {name}B = true := by\n"
               f"  have h : join3 {args} {tail} = true := by\n"
               f"    simp only [join3, {name}_bk, Bool.true_and]\n    exact {proof}\n"
               f"  exact join3Grp_of (by decide) h" + NL)
    return "".join(out)


def theorem(g, part, chunk=CHUNK):
    name = g["nid"].lower()
    ds = lean_list(g["ds"])
    C8, c, t = g["C8"], g["c"], g["t"]
    v = math.prod(g["ds"])
    wl = lambda xs: wrap(lean_list(xs), "  ", "    ")
    zv = lambda vec: f"zs{part} {lean_list([x + 64 for x in vec])}"
    vdefs = "\n".join(f"def {name}V0_{i} : List ℤ :=\n{wrap(zv(x), '  ', '    ')}\n" for i, x in enumerate(g["VL0"]))
    adef = f"set_option maxHeartbeats 0 in\n-- a long literal\ndef {name}A : List (List ℤ) :=\n{wl([zv(a) for a in g['A']])}\n"
    bdef = (f"set_option maxHeartbeats 0 in\n-- a long literal\ndef {name}B : List (ℕ × List (List ℤ)) :=\n"
            + wl([f"({sum(x * 4 ** y for y, x in enumerate(k))}, {lean_list([zv(x) for x in bk])})" for k, bk in g["Bk"].items()])
            + "\n")
    jv = "\n".join(jproof(name, i, g, chunk) for i in range(len(g["VL0"])))
    js = " ".join(f"{name}_j{i}" for i in range(len(g["VL0"])))
    as_, us = g["as_"], g["us"]
    doc = (f"{g['nid']}: V = {' × '.join(f'ZMod {d}' for d in g['ds'])}, x ↦ {t}x, c = {c}; "
           f"{len(g['L0'])} contractions, {len(g['L1'])} channels, {sum(g['ops'])} join tests")
    return f"""{wrap(f"/-- {doc}. -/", "", "", 95)}
def {name}L0 : List (List ℕ) :=
{wl([lean_list(u) for u in g['L0']])}

/-- {g['nid']}'s fixed channels of order 2. -/
def {name}L1 : List (List ℕ) :=
{wl([lean_list(u) for u in g['L1']])}

{kj.list_thm(name, "l0", ds, C8, g['k'], g['lam'], t, g['s'], name + "L0", g['S0'])}
{kj.list_thm(name, "l1", ds, C8, g['n'], 0, t, g['s2'], name + "L1", g['S1'])}
{vdefs}
def {name}VL0 : List (List ℤ) :=
{wl([f"{name}V0_{i}" for i in range(len(g['VL0']))])}

set_option maxHeartbeats 0 in
-- a long literal
def {name}VL1 : List (List ℤ) :=
{wl([zv(x) for x in g['VL1']])}

{adef}
{bdef}
theorem {name}_v0 :
    onGrp {ds} (fun v add => decide ({name}L0.map (vecOf v add {t} {C8}) = {name}VL0)) =
      true := by
  decide +kernel

theorem {name}_v1 :
    onGrp {ds} (fun v add => decide ({name}L1.map (vecOf v add {t} {C8}) = {name}VL1)) =
      true := by
  decide +kernel

theorem {name}_a :
    onGrp {ds} (fun v add => decide (cands v add {name}VL1 = {name}A)) = true := by
  decide +kernel

theorem {name}_bk : Klein3.bucketsOK {v} {name}A {name}B = true := by
  decide +kernel

{jv}
/-- {g['nid']} has no SDS (the real level on C₂³ × V). -/
theorem {name}_not_hasSDS (inst : Fintype (Grp {lean_list(g['ms'])})) :
    ¬ @HasSDS (Grp {lean_list(g['ms'])}) _ inst {g['k']} {lean_int(g['lam'])} :=
  not_hasSDS_of_klein3Row (ms := {lean_list(g['ms'])}) (ds := {ds})
    (as₁ := {lean_list(as_[0])})
    (as₂ := {lean_list(as_[1])}) (as₃ := {lean_list(as_[2])}) (us₁ := {lean_list(us[0])})
    (us₂ := {lean_list(us[1])}) (us₃ := {lean_list(us[2])}) (c := {c})
    (k := {g['k']}) (n := {g['n']}) (t := {t}) (s := {g['s']}) (s₂ := {g['s2']})
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) {name}_l0 {name}_l1 {name}_v0 {name}_v1 {name}_a
    (Bk := {name}B) (fun E₀ hE => by
      simp only [{name}VL0, List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with {" | ".join("rfl" for _ in g['VL0'])}
      exacts [{", ".join(js.split())}]) inst
"""


def write(R, part, ids, chunk=CHUNK):
    rows = []
    for nid in ids:
        g = check(R, nid)
        if hyps(g):
            raise ValueError(f"{nid}: hypotheses false: {', '.join(hyps(g))}")
        if not g["killed"]:
            raise ValueError(f"{nid}: the join has a solution")
        rows.append(g)
        print(nid, len(g["L0"]), len(g["L1"]), "ops", g["ops"], flush=True)
    out_dir = ROOT / "lean" / "SignedDifferenceSets" / FOLDER
    out_dir.mkdir(exist_ok=True)
    body = "\n".join(theorem(g, part, chunk) for g in rows)
    intro = wrap(f"{len(rows)} rows ({', '.join(g['nid'] for g in rows)}), each closed by "
                 f"`not_hasSDS_of_klein3Row`: the lists of fixed contractions and fixed channels of order 2 "
                 f"(complete by `cosetListCheck`) admit no choice of seven signed translates meeting `full8` at "
                 f"every point (generated by `solver/klein3rows.py`).", "", "")
    (out_dir / f"Part{part}.lean").write_text(f"""module

public import SignedDifferenceSets.Klein3

/-!
# Rows killed by the real level on C₂³ × V (G2 round 3, R87), part {part}

{intro}
-/

@[expose] public section

namespace SignedDifferenceSets.{FOLDER}

open CosetSearch KleinJoin Klein3

set_option maxRecDepth 100000
set_option Elab.async false

/-- Vectors written shifted into ℕ (cheap to elaborate). -/
def zs{part} (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ) - 64

/-- Residue keys written in ℕ. -/
def zk{part} (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ)

{body}
end SignedDifferenceSets.{FOLDER}
""", encoding="utf-8", newline="\n")
    tsv = ROOT / "scratch" / "w19" / "r87" / f"klein3-{part}.tsv"
    with open(tsv, "w", encoding="utf-8", newline="\n") as f:
        for g in rows:
            f.write(f"{g['nid']}\tnone\tG2 round 3 (R87 Angle 3 / Angle 1): contraction and seven channels of order 2 on "
                    f"C2^3 x V, fixed lists (C10, Tan u = 2) admit no choice meeting the mod-8 coset sums; "
                    f"lean/SignedDifferenceSets/{FOLDER}/Part{part}.lean\t"
                    f"SignedDifferenceSets.{FOLDER}.{g['nid'].lower()}_not_hasSDS\n")


def main():
    R = kj.fam_rows()
    if sys.argv[1] == "check":
        for nid in sys.argv[2:]:
            try:
                g = check(R, nid)
            except AssertionError as e:
                print(nid, "out of scope", e, flush=True)
                continue
            print(nid, g["ms"], g["ds"], "c", g["c"], "t", g["t"], "L0", len(g["L0"]), "L1", len(g["L1"]),
                  "A", len(g["A"]), "ops", g["ops"], "killed", g["killed"], "false", hyps(g), flush=True)
    elif sys.argv[1] == "write":
        ids = sys.argv[3:]
        chunk = int(ids.pop(ids.index("--chunk") + 1)) if "--chunk" in ids else CHUNK
        write(R, sys.argv[2], [a for a in ids if a != "--chunk"], chunk)


if __name__ == "__main__":
    main()


def control_block(g, part, label):
    """Lists, vectors and `join3 = false` at the first entry with a choice (a control that must stay alive)."""
    name = label
    ds = lean_list(g["ds"])
    C8, c, t = g["C8"], g["c"], g["t"]
    v = math.prod(g["ds"])
    wl = lambda xs: wrap(lean_list(xs), "  ", "    ")
    zv = lambda vec: f"zs{part} {lean_list([x + 64 for x in vec])}"
    i = next(j for j, E0 in enumerate(g["VL0"]) if not join3(c, E0, g["A"])[0])
    bk = join3(c, g["VL0"][i], g["A"])[3]
    return f"""/-- Control {label}: {g['nid']} on `Grp {lean_list(g['ms'])}`, `(k, λ) = ({g['k']}, {g['lam']})`. -/
def {name}L0 : List (List ℕ) :=
{wl([lean_list(u) for u in g['L0']])}

def {name}L1 : List (List ℕ) :=
{wl([lean_list(u) for u in g['L1']])}

{kj.list_thm(name, "l0", ds, C8, g['k'], g['lam'], t, g['s'], name + "L0", g['S0'])}
{kj.list_thm(name, "l1", ds, C8, g['n'], 0, t, g['s2'], name + "L1", g['S1'])}
/-- A list missing an entry is refused. -/
example : onGrp {ds} (fun v add => cosetListCheck v add {C8} {g['n']} 0 {t} {g['s2']} {name}L1.tail) =
    false := by
  decide +kernel

def {name}E : List ℤ :=
{wrap(zv(g['VL0'][i]), '  ', '    ')}

theorem {name}_e :
    onGrp {ds} (fun v add =>
      decide (({name}L0.map (vecOf v add {t} {C8})).getD {i} [] = {name}E)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a long literal
def {name}VL1 : List (List ℤ) :=
{wl([zv(x) for x in g['VL1']])}

theorem {name}_v1 :
    onGrp {ds} (fun v add =>
      decide ({name}L1.map (vecOf v add {t} {C8}) = {name}VL1)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a long literal
def {name}A : List (List ℤ) :=
{wl([zv(a) for a in g['A']])}

theorem {name}_a :
    onGrp {ds} (fun v add => decide (cands v add {name}VL1 = {name}A)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- a long literal
def {name}B : List (ℕ × List (List ℤ)) :=
{wl([f"({sum(x * 4 ** y for y, x in enumerate(k))}, {lean_list([zv(x) for x in b])})" for k, b in bk.items()])}

/-- The join finds a choice: the control stays alive. -/
example : join3 {c} {v} {name}E {name}A {name}B = false := by
  decide +kernel
"""


def write_tests(R, ctl):
    part = "T"
    blocks = []
    for label, nid in ctl:
        g = check(R, nid)
        assert not g["killed"]
        blocks.append(control_block(g, part, label))
    text = f"""module

public import SignedDifferenceSets.Klein3

/-!
# Tests for the real level on C₂³ × V (R87)

Controls stay alive: the CW(104, 36) `(1 + a + b − ab) × CW(13, 9)` on `Z2³ × Z13` (R87's
control) and the open row N33899 (alive in R87's join) have complete lists and a choice in
`join3`. A list missing an entry is refused by `cosetListCheck`. Generated by
`solver/klein3rows.py tests`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.Klein3

open CosetSearch KleinJoin SignedDifferenceSets.Klein3

set_option maxRecDepth 100000
set_option Elab.async false

/-- Vectors written shifted into ℕ (cheap to elaborate). -/
def zs{part} (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ) - 64

/-- Residue keys written in ℕ. -/
def zk{part} (l : List ℕ) : List ℤ := l.map fun u => (u : ℤ)

{NL.join(blocks)}
end SignedDifferenceSets.Tests.Klein3
"""
    (ROOT / "lean" / "SignedDifferenceSets" / "Tests" / "Klein3.lean").write_text(text, encoding="utf-8", newline="\n")


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "tests":
    R = kj.fam_rows()
    R["CW104"] = (104, 36, 0, [2, 2, 2, 13])
    write_tests(R, [("cw104", "CW104"), ("n33899", "N33899")])
