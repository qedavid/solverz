"""R90's descent rows (D-sds, C56 after D, C26 halving), written as Lean.

`r90rows.py`: writes lean/SignedDifferenceSets/DividedDescentRows/Part01.lean and
scratch/w19/settle-r90.tsv (A rows), scratch/w19/settle-r90-new.tsv (H228 rows).
Each certificate is computed and checked here; the kernel rechecks it. Standard library only.
"""
import math
from pathlib import Path

import halfrows as H
from marows import conj_exp, crt, lst, map_ok, surj_cert, vp, wrap

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lean" / "SignedDifferenceSets" / "DividedDescentRows" / "Part01.lean"
NL = "\n"
NEW = {"N44167", "N44565", "N44566", "N52049"}  # rows of the H228 pool

# D-sds: (id, ms, k, lam, ms', q, citing theorem of the divided row on Grp ms')
DSDS = [("N44565", [10, 40], 247, 22, [10, 10], 3, "LineBlockRows.Part00.N2057.not_hasSDS", "N2057"),
        ("N44566", [20, 20], 247, 22, [10, 10], 3, "LineBlockRows.Part00.N2057.not_hasSDS", "N2057")]
# C56 after D: (id, ms, k, lam, M, p, e, q)
C56D = [("N44080", [399], 206, 31, 21, 7, 3, 5), ("N44099", [399], 234, 59, 21, 7, 3, 5),
        ("N44167", [399], 325, 150, 21, 7, 3, 5)]
# C26 halving: (id, ms, k, lam, citing theorem of the halved row, its id)
HALF = [("N43534", [3, 132], 204, 8, "RuleQSignRows.n9512_not_hasSDS", "N9512"),
        ("N52049", [3, 144], 216, 20, "OrbitFibreRows.Part04.N11278.not_hasSDS", "N11278")]


def isqrt_exact(x):
    r = math.isqrt(x)
    assert r * r == x, x
    return r


def dsds(nid, ms, k, lam, ms2, q, thm, did):
    v, h = math.prod(ms), math.prod(ms2)
    c = v // h
    A = [[1 if a == b else 0 for a in range(len(ms))] for b in range(len(ms2))]
    P = A
    assert map_ok(ms, ms2, A) and surj_cert(ms, ms2, A, P)
    i = conj_exp(q, math.lcm(*ms2))
    assert i and h % q
    n = k - lam
    j = vp(n, q) // 2
    m = q ** j
    n1 = n // m ** 2
    s0 = isqrt_exact(k + lam * (v - 1))
    # b: the residue of s0 / h mod m, centred so that every |y| <= c in its class is within m
    bs = [b for b in range(-c, c + 1) if (s0 - h * b) % m == 0
          and all(abs(y - b) <= m for y in range(-c, c + 1) if (y - b) % m == 0)]
    b = bs[0]
    num = lam * c + h * b * b - 2 * b * s0
    assert num % (m * m) == 0
    lam2 = num // (m * m)
    k2 = n1 + lam2
    lam_l = f"({lam})" if lam < 0 else str(lam)
    s0_l = f"{s0}"
    b_l = f"({b})" if b < 0 else str(b)
    return f"""/-- {nid}: D-sds on `Grp {lst(ms2)}` (`q = {q}`, `m = {m}`, `c = {c}`, `b = {b}`): the divided
coset sums would be an SDS ({h}, {k2}, {lam2}) = {did}, which has none. -/
theorem {nid.lower()}_not_hasSDS (inst : Fintype (Grp {lst(ms)})) :
    ¬ @HasSDS (Grp {lst(ms)}) _ inst {k} {lam_l} :=
  not_hasSDS_of_descRow (ms := {lst(ms)}) (ms' := {lst(ms2)}) (A := {lst([lst(a) for a in A])})
    (P := {lst([lst(a) for a in P])}) (c := {c}) (q := {q}) (i := {i}) (j := {j}) (n₁ := {n1})
    (s₀ := {s0_l}) (b := {b_l}) (k' := {k2}) (lam' := {lam2}) (by decide +kernel)
    (Grp.fintype _ (by decide))
    (fun h => {thm} ((hasSDS_congr_fintype _ _ _ _).1 h)) inst
""", f"D-sds on Z_{'xZ_'.join(map(str, ms2))} (C5 mod {m}, divided row {did}; R90)"


def c56d(nid, ms, k, lam, M, p, e, q):
    v = math.prod(ms)
    c = v // M
    i = conj_exp(q, M)
    n = k - lam
    j = vp(n, q) // 2
    assert n == p * q ** (2 * j) and M == p * e and M % q
    t = next(t for t in range(1, M) if t % e == 1 and pow(t, p - 1, M) == 1
             and len({pow(t, a, p) for a in range(p)}) == p - 1)
    w = next(w for w in range(p) if (t - 1) * w % p == 1)
    lam_l = f"({lam})" if lam < 0 else str(lam)
    return f"""/-- {nid}: `n = {p} · {q ** j}²`, C5 mod {q ** j} on ZMod {M} = ZMod ({p} · {e}) (c = {c}), then C56
(inertia element t = {t}). -/
theorem {nid.lower()}_not_hasSDS : ¬ HasSDS (ZMod {M * c}) {k} {lam_l} :=
  not_hasSDS_of_inertiaDescRow (ms := {lst(ms)}) (A := [1]) (P := [1]) (M := {M}) (c := {c})
    (p := {p}) (e := {e}) (t := {t}) (w := {w}) (q := {q}) (i := {i}) (j := {j})
    (by decide +kernel) _
""", f"C56 after D (C5 mod {q ** j} on Z_{M}, then false_of_inertia p = {p}, e = {e}; R90)"


def half(nid, ms, k, lam, thm, did):
    v = math.prod(ms)
    s_ix = next(t for t, x in enumerate(ms) if x % 2 == 0)
    pj = 2 ** vp(ms[s_ix], 2)
    r = pj // 2
    odd = [x // 2 ** vp(x, 2) for x in ms]
    srcs = [t for t, x in enumerate(odd) if x > 1]
    ks = [odd[t] for t in srcs]
    i = conj_exp(2, math.lcm(*ks))
    A = [[0] * s_ix + [1]] + [[0] * t + [1] for t in srcs]
    P = [[0] * s_ix + [crt(1, pj, 0, odd[s_ix])]]
    for t, d in zip(srcs, ks):
        P.append([0] * t + [crt(1, d, 0, pj) if t == s_ix else 1 % d])
    assert map_ok(ms, [2 * r] + ks, A) and surj_cert(ms, [2 * r] + ks, A, P) and v == 2 * r * math.prod(ks)
    k2, lam2 = (k + lam) // 4, lam // 2
    ms2 = H.inv_factors([r] + ks)
    B, Q = H.forms_onto(ms2, [r] + ks)
    L = lambda xs: lst([lst(a) for a in xs])
    cert = f"⟨{r}, {i}, {lst(ks)}, {L(A)}, {L(P)}, {lst(ms2)}, {k2}, {lam2}, {L(B)}, {L(Q)}⟩"
    return f"""/-- {nid}: C26 halving (r = {r}), halved row {did} SDS({v // 2},{k2},{lam2},{lst(ms2)}) has no SDS. -/
theorem {nid.lower()}_not_hasSDS (inst : Fintype (Grp {lst(ms)})) :
    ¬ @HasSDS (Grp {lst(ms)}) _ inst {k} {lam} :=
  have inst' : Fintype (Grp {lst(ms2)}) := Grp.fintype _ (by decide)
  HalfCert.not_hasSDS (w := ⟨{nid[1:]}, {lst(ms)}, {k}, {lam}⟩)
    (c := {cert})
    (by decide +kernel) inst'
    (fun h => {thm} ((hasSDS_congr_fintype _ _ _ _).1 h)) inst
""", f"C26 halving (halved row {did}; R90 rerun)"


def main():
    blocks, tsv = [], []
    for row in DSDS:
        blocks.append(dsds(*row) + (row[0],))
    for row in C56D:
        blocks.append(c56d(*row) + (row[0],))
    for row in HALF:
        blocks.append(half(*row) + (row[0],))
    blocks = [(NL.join(wrap(line.strip(), " " * (len(line) - len(line.lstrip()))) if len(line) > 100 else line
                       for line in b.split(NL)), why, nid) for b, why, nid in blocks]
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text(f"""module

public import SignedDifferenceSets.DividedDescent
public import SignedDifferenceSets.MaDescentFull
public import SignedDifferenceSets.LineBlockRows.Part00
public import SignedDifferenceSets.RuleQSignRows.Part01
public import SignedDifferenceSets.OrbitFibreRows.Part04

/-!
# Rows of R90's descent D

{len(blocks)} rows: D-sds (`not_hasSDS_of_descRow`) {", ".join(r[0] for r in DSDS)}; C56 after D
(`not_hasSDS_of_inertiaDescRow`) {", ".join(r[0] for r in C56D)}; C26 halving (`HalfCert.not_hasSDS`)
{", ".join(r[0] for r in HALF)}. Generated by `solver/r90rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.DividedDescentRows

open DividedDescent

set_option maxRecDepth 100000

{NL.join(b for b, _, _ in blocks)}
end SignedDifferenceSets.DividedDescentRows
""", encoding="utf-8", newline=NL)
    a, new = [], []
    for _, why, nid in blocks:
        line = f"{nid}\tnone\t{why}; DividedDescentRows Part01\tSignedDifferenceSets.DividedDescentRows.{nid.lower()}_not_hasSDS\n"
        (new if nid in NEW else a).append(line)
    (ROOT / "scratch" / "w19" / "settle-r90.tsv").write_text("".join(a), encoding="utf-8", newline=NL)
    (ROOT / "scratch" / "w19" / "settle-r90-new.tsv").write_text("".join(new), encoding="utf-8", newline=NL)
    print(len(blocks), "rows")


if __name__ == "__main__":
    main()
