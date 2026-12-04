"""Lean rows for tomolat.py: lean/SignedDifferenceSets/TomographyLatRows/N<id>.lean (Tomography.not_hasSDS_sym).

The list hypothesis by orbSearch (`lists_of_orbSearch`) or by the lattice split (`lists_of_split`, the branch text of
quotsplitrows.py with the accepting leaf `goodL`); the scaling representatives `rp` (`repOK`); the closing search
below every pair of `rp` passing rows 0 and 1 (`closes_sym`, `frontOK`): pairs up to TSLICE nodes in batches, larger
ones split by `tomoGoL_of_top`. Node counts and fronts come from the Rust mirror x_tomogol (node for node).
"""
import os
import subprocess

import quotsplitrows as QS
import tomoquot as Q
import tomorows as T

DIR = "lean/SignedDifferenceSets/TomographyLatRows"
TSLICE = int(os.environ.get("TSLICE", 6000))
BIN = os.path.abspath(os.environ.get("TOMOGOL", "scratch/tomo-lists/target/release/x_tomogol.exe"))


def scale(p, a, w):
    return tuple(w[a * i % p] for i in range(p))


def reps(p, W):
    return sorted({min(scale(p, a, w) for a in range(1, p)) for w in W})


def run(*args):
    return subprocess.run([BIN, *map(str, args)], capture_output=True, text=True, check=True).stdout.split("\n")


def plan_close(a):
    """Pairs of rp (W indices) passing rows 0, 1 with subtree sizes; split fronts for the large ones."""
    p, W = a["p"], a["W"]
    gol = a["gol_file"]
    R = reps(p, W)
    idx = {w: i for i, w in enumerate(W)}
    rp_file = gol + ".reps"
    open(rp_file, "w").write(" ".join(str(idx[r]) for r in R))
    out = run(gol, "sym", rp_file, 2e9)
    pairs = []
    for ln in out:
        f = ln.split()
        if not f:
            continue
        if f[0] == "total":
            assert f[1].isdigit(), ln
            a["snodes"] = int(f[1])
            continue
        pairs.append((int(f[0]), int(f[1]), int(f[2])))
    small, split = [], []
    for nodes, i0, i1 in pairs:
        if nodes <= TSLICE:
            small.append((nodes, i0, i1))
            continue
        m = 1
        while True:
            lines = run(gol, "front", m, 2e9, i0, i1)
            fr = [ln.split() for ln in lines if ln and not ln.startswith("top")]
            sizes = [int(x[0]) for x in fr]
            if max(sizes) <= TSLICE or m == p - 1:
                break
            m += 1
        split.append((nodes, i0, i1, m, [(int(x[0]), [int(y) for y in x[1:]]) for x in fr]))
    a.update(rp=R, small=small, split=split)
    return a


def batches(items, cap):
    out, cur, acc = [], [], 0
    for n, it in items:
        if cur and acc + n > cap:
            out.append((cur, acc))
            cur, acc = [], 0
        cur.append(it)
        acc += n
    if cur:
        out.append((cur, acc))
    return out


def chain(names):
    return " ++ ".join(names)


def mem_proof(names, thms, whole, indent="  "):
    """`∀ q ∈ whole, P q` from `thms[j] : (names[j].all P) = true`, whole = names[0] ++ … ."""
    if len(names) == 1:
        return [f"{indent}simp only [{whole}] at hq", f"{indent}exact List.all_eq_true.1 {thms[0]} q hq"]
    rows_ = [" | ".join(["h"] * min(20, len(names) - i)) for i in range(0, len(names), 20)]
    pat = f"{indent}rcases hq with " + (" |\n" + indent + "    ").join(rows_)
    out = [f"{indent}simp only [{whole}, List.mem_append] at hq", pat]
    out += [f"{indent}· exact List.all_eq_true.1 {t} q h" for t in thms]
    return out


def lat_block(a):
    """The lattice split as a namespace `Lat` ending in `Lat.hW`."""
    pr, p, k, lam, s = a["pr"], a["p"], a["k"], a["lam"], a["s"]
    stats = [(bits, B, C, nodes) for bits, B, C, nodes in a["br"]]
    txt = QS.problem_block("Lat", pr, stats)
    cut = txt.index("/-- No vector on `H` meets the demands")
    txt = txt[:cut]
    assert f"(({p} : ℕ) : ℤ)" in txt
    txt = txt.replace(f"(({p} : ℕ) : ℤ)", f"((1 * {p} : ℕ) : ℤ)")
    txt = txt.replace("/-- No vector meets the demands and the rows mod `q`. -/",
                      "/-- Every vector meeting the demands and the rows mod `q` is accepted. -/")
    txt = txt.replace("abbrev Bc := BConcl ", "abbrev Bc := MConcl ")
    txt = txt.replace("abbrev Tc := TConcl ", "abbrev Tc := TMConcl ")
    # partial applications: append the leaf's acceptance `goodL p w` after the demand arguments
    dem_end = f"({s} : ℤ)\n"
    i = txt.index("abbrev Bc := MConcl ")
    j = txt.index(dem_end, i) + len(dem_end) - 1
    txt = txt[:j] + f" (goodL {p} w)" + txt[j:]
    i = txt.index("abbrev Tc := TMConcl ")
    j = txt.index(dem_end, i) + len(dem_end) - 1
    txt = txt[:j] + f" (goodL {p} w)" + txt[j:]
    txt = txt.replace("/-- A leaf fails the demands. -/", "/-- A leaf fails the demands or is accepted. -/")
    i = txt.index("abbrev fl : List ℤ → Bool := fun y => !vecOK ")
    j = txt.index(" y\n", i)
    txt = txt[:j] + f" y ||\n    goodL {p} w y" + txt[j + 2:]
    txt = txt.replace("bconcl_of_branchOK", "mconcl_of_branchOK").replace("tconcl_nil", "tmconcl_nil")
    txt = txt.replace("tconcl_cons", "tmconcl_cons")
    order = [pr.first] + pr.rest_selfs + pr.rest_pairs
    cname = {ci: f"cl{i}" for i, ci in enumerate(order)}
    selfs_l = "[" + ", ".join(cname[ci] for ci in pr.rest_selfs) + "]"
    pairs_l = "[" + ", ".join(cname[ci] for ci in pr.rest_pairs) + "]"
    txt += (f"/-- Every centred vector on `ZMod {p}` meeting the demands with sum `s` is in `w`. -/\n"
            f"theorem hW : ∀ b : ZMod {p} → ℤ, Demands (1 * {p}) {k} ({lam} : ℤ) b → ∑ h, b h = ({s} : ℤ) →\n"
            f"    ∑ x, ((b x : ℤ) : ZMod {p}) * x = 0 → (∀ h, b (((1 : ℕ) : ZMod {p}) * h) = b h) →\n"
            f"    vecOf {p} b ∈ w :=\n"
            f"  lists_of_split (hq := prime_q) (by norm_num) (ds := {QS.lst(pr.ds)}) (c0 := {cname[pr.first]})\n"
            f"    (selfs := {selfs_l}) (pairs := {pairs_l}) (by decide +kernel) (by decide +kernel) tj\n"
            f"    (by decide +kernel) 1\n\nend Lat\n")
    return QS.wrap_lines(txt)


def write_row(a):
    plan_close(a)
    id_, p, k, lam, s, n = a["id"], a["p"], a["k"], a["lam"], a["s"], a["n"]
    W, rp = a["W"], a["rp"]
    leaf = f"(leafQ {p} {s} 1)"
    lat = a["route"] == "lattice"
    imp = "TomographyLattice" if lat else "TomographyQuot"
    if lat:
        lst_doc = (f"No multiplier; `q = {a['q']}` divides `n = k − λ = {n}`: the mod-`q` split on `ZMod {p}` "
                   f"(C24, `lists_of_split`;\n{len(a['br'])} branches, {a['vnodes']} lattice nodes) lists the "
                   f"{len(W)} centred line vectors of `w`.")
    else:
        cong = ", ".join(f"`{q}^{f} ≡ {a['t']}`" for q, e, f in a["fs"])
        lst_doc = (f"`t = {a['t']}` is a multiplier (C10': {cong} mod {p}); `orbSearch` ({a['vnodes']} nodes) lists "
                   f"the\n{len(W)} centred line vectors fixed by `h ↦ {a['t']} h` (`w`).")
    nsplit = len(a["split"])
    opens = "Tomography QuotSplit ModQSplit" if lat else "Tomography"
    out = [f"""module

public import SignedDifferenceSets.{imp}
public import SignedDifferenceSets.TomographySym

/-!
# {id_}: no SDS ({a['v']}, {k}, {lam}) in C{p} × C{p} (I23, line tomography, WP2.3)

`s = {s}`, `{p} ∤ s`. {lst_doc}
Up to `(a, b) ↦ (α a, β b)` lines 0 and 1 take one of the {len(rp)} scaling representatives `rp`
(`not_hasSDS_sym`); below the {len(a['small']) + nsplit} pairs passing the certificate's first two levels
`tomoGoL` ({a['snodes']} nodes) finds no choice with line sums `{p} z + s`, `|z| ≤ 1` (`closes_sym`).
Generated by `solver/tomolat.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.TomographyLatRows.{id_}

open {opens}

set_option maxRecDepth 100000
-- large literal lists
set_option maxHeartbeats 0
-- one kernel check at a time
set_option Elab.async false

/-- `{p}` is prime. -/
local instance fact : Fact (Nat.Prime {p}) := ⟨by norm_num⟩

/-- The centred line vectors. -/
def w : List (List ℤ) :=
  {T.fmt([list(x) for x in W], '  ')}
"""]
    if lat:
        out.append(lat_block(a))
        lists = "Lat.hW"
        mult = "(Or.inl rfl)"
        t = 1
    else:
        t = a["t"]
        out.append(f"""/-- `orb h`: the orbit of `h` under `h ↦ {t} h`, numbered by smallest elements. -/
def orb : List ℕ :=
  {T.fmt(a['orb'], '  ')}

/-- The orbit sizes. -/
def sz : List ℕ :=
  {T.fmt(a['sz'], '  ')}

/-- The orbits' smallest elements. -/
def rep : List ℕ :=
  {T.fmt(a['reps'], '  ')}

/-- `h ≡ {t} ^ ex h · rep (orb h) (mod {p})`. -/
def ex : List ℕ :=
  {T.fmt(a['ex'], '  ')}

theorem ho : orbOK {p} {t} orb sz rep ex = true := by decide +kernel

-- {a['vnodes']} nodes
theorem hV : orbSearch {Q.lean_args(a)}
    orb sz w = true := by
  decide +kernel
""")
        lists = "(lists_of_orbSearch hV ho)"
        mult = f"(Or.inr ⟨{n}, {T.flat([tuple(f) for f in a['fs']])}, by norm_num, by decide +kernel⟩)"
    out.append(f"""/-- The scaling representatives. -/
def rp : List (List ℤ) :=
  {T.fmt([list(x) for x in rp], '  ')}

theorem hrep : repOK {p} w rp = true := by decide +kernel

/-- The certificate: per depth, vectors on the numbers `x = a p + b`. -/
def ws : List (List (List ℤ)) :=
  {T.fmt([[list(x) for x in wd] for wd in a['ws']], '  ')}

/-- `certRows` of `ws`, stored so that `tomoGoL` reads them. -/
def rows : List (List Tomography.Row) :=
  {T.fmt([[(list(Ps), t_) for Ps, t_ in rd] for rd in a['R']], '  ')}

""")
    P1 = p + 1
    for d in range(P1):
        out.append(f"theorem hc{d} : (ws.getD {d} []).all (vanishes {p} {d}) = true := by decide +kernel\n")
        out.append(f"theorem hR{d} : (ws.getD {d} []).map (rowOf {p} {s} {d}) = rows.getD {d} [] := by\n"
                   f"  decide +kernel\n")
    cases_c = "\n".join(f"  | {d}, _ => hc{d}" for d in range(P1))
    cases_r = "\n".join(f"  | {d}, _ => hR{d}" for d in range(P1))
    out.append(f"""theorem hc : certOK {p} ws = true :=
  certOK_of_parts (by decide +kernel) fun d hd => match d, hd with
{cases_c}
  | _ + {P1}, hd => absurd hd (by omega)

theorem hR : certRows {p} {s} ws = rows :=
  certRows_of_parts (by decide +kernel) fun d hd => match d, hd with
{cases_r}
  | _ + {P1}, hd => absurd hd (by rw [show ws.length = {P1} by decide +kernel]; omega)
""")
    names, thms = [], []
    pr_ = lambda i0, i1: [list(W[i1]), list(W[i0])]  # noqa: E731  newest first
    for j, (b, bn) in enumerate(batches([(nd, pr_(i0, i1)) for nd, i0, i1 in a["small"]], TSLICE)):
        out.append(f"/-- Pairs, batch {j} ({bn} nodes). -/")
        out.append(f"def pairs_{j} : List (List (List ℤ)) :=\n  {T.fmt(b, '  ')}\n")
        out.append(f"theorem pp_{j} :\n    (pairs_{j}.all fun q => tomoGoL {p} {leaf} w (rows.drop 2) q) = true := by\n"
                   f"  decide +kernel\n")
        names.append(f"pairs_{j}")
        thms.append(f"pp_{j}")
    for i, (nodes, i0, i1, m, fr) in enumerate(a["split"]):
        q = pr_(i0, i1)
        items = [(nd, [list(W[x]) for x in reversed(ix)]) for nd, ix in fr]
        bs = batches(items, TSLICE)
        bn = []
        for j, (b, sz_) in enumerate(bs):
            out.append(f"/-- Pair {i}: nodes {m} levels down, batch {j} ({sz_} nodes). -/")
            out.append(f"def sub{i}_{j} : List (List (List ℤ)) :=\n  {T.fmt(b, '  ')}\n")
            out.append(f"theorem sp{i}_{j} :\n    (sub{i}_{j}.all fun q => tomoGoL {p} {leaf} w ((rows.drop 2).drop {m}) q)"
                       f" =\n      true := by\n  decide +kernel\n")
            bn.append(f"sub{i}_{j}")
        whole = f"sub{i}"
        out.append(f"/-- Pair {i}: the nodes {m} levels down. -/\ndef {whole} : List (List (List ℤ)) :=\n  "
                   f"{chain(bn)}\n")
        out.append(f"/-- Pair {i}. -/\ndef pair{i} : List (List ℤ) := {T.fmt(q, '  ')}\n")
        out.append(f"theorem top{i} : tomoTopL {p} {leaf} w {whole} {m} (rows.drop 2) pair{i} = true := by\n"
                   f"  decide +kernel\n")
        proof = mem_proof(bn, [f"sp{i}_{j}" for j in range(len(bn))], whole)
        out.append(f"-- {nodes} nodes\ntheorem big{i} : ([pair{i}].all fun q => tomoGoL {p} {leaf} w (rows.drop 2) q) ="
                   f" true := by\n  rw [List.all_eq_true]\n  intro q hq\n  rw [List.mem_singleton.1 hq]\n"
                   f"  refine tomoGoL_of_top {m} (rows.drop 2) pair{i} top{i} fun q hq => ?_\n" + "\n".join(proof) + "\n")
        names.append(f"[pair{i}]")
        thms.append(f"big{i}")
    out.append(f"/-- Every pair of `rp` passing the first two levels. -/\ndef front : List (List (List ℤ)) :=\n  "
               f"{chain(names)}\n")
    out.append(f"theorem hf : frontOK {p} rows rp front = true := by decide +kernel\n")
    proof = mem_proof(names, thms, "front")
    out.append(f"theorem hb : ∀ q ∈ front, tomoGoL {p} {leaf} w (rows.drop 2) q = true := by\n  intro q hq\n"
               + "\n".join(proof) + "\n")
    out.append(f"""/-- {id_}: `ZMod {p} × ZMod {p}` has no signed difference set
with parameters ({a['v']}, {k}, {lam}). -/
theorem not_hasSDS : ¬ HasSDS (ZMod {p} × ZMod {p}) {k} {lam} :=
  not_hasSDS_sym {p} (by norm_num) (by decide) (t := {t}) {mult}
    {lists} hrep (closes_sym hc hR hf hb)

end SignedDifferenceSets.TomographyLatRows.{id_}
""")
    os.makedirs(DIR, exist_ok=True)
    path = f"{DIR}/{id_}.lean"
    text = QS.wrap_lines("\n".join(out))
    open(path, "w", encoding="utf-8", newline="\n").write(text)
    for i, ln in enumerate(text.split("\n"), 1):
        assert len(ln) <= 100, (path, i, len(ln))
    return path
