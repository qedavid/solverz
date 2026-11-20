"""Classes of a p-group quotient for F3's block rules (FibreBlock.lean, FibreRules.lean).

A row's group is `Grp ms`; `qforms` (form over ms, modulus) give a p-group quotient Q, `vforms` the
quotient V = G/U (p self-conjugate there). A class is a cyclic quotient Q -> Z_d (d = r p), up to
units of Z_d; its map to `Grp [d] ++ vs` is one form for Z_d plus V's forms. Preimages of the unit
vectors certify surjectivity (`SurjCert`). `bracket` checks the subgroup identity on ker rho.
"""
import itertools
import math
import sys


def forms_of_class(c, qforms, ms, d):
    """Compose Q -> Z_d (coefficients c) with G -> Q: one form over ms, reduced mod d."""
    out = []
    for g in range(len(ms)):
        out.append(sum(ci * f[g] for ci, (f, _) in zip(c, qforms)) % d)
    return out


def classes(qforms, p):
    """All cyclic quotients of Q = prod Z_{q_i}, as (d, coefficient tuple), up to units."""
    qs = [q for _, q in qforms]
    expo = max(qs)
    seen = set()
    out = []
    d = p
    while d <= expo:
        # c_i in Z_d with d | c_i q_i
        ranges = [range(0, d, d // math.gcd(d, q)) for q in qs]
        units = [u for u in range(1, d) if u % p != 0]
        for c in itertools.product(*ranges):
            if all(x % p == 0 for x in c):
                continue  # not onto Z_d
            canon = min(tuple((u * x) % d for x in c) for u in units)
            if (d, canon) in seen:
                continue
            seen.add((d, canon))
            out.append((d, canon))
        d *= p
    return out


def elems(ms):
    return itertools.product(*[range(m) for m in ms])


def ev(form, x, mod):
    return sum(a * b for a, b in zip(form, x)) % mod


def preimages(ms, forms_mods):
    """For each unit vector of prod Z_{mod}, an element of Grp ms mapping onto it."""
    target = []
    for t in range(len(forms_mods)):
        want = tuple(1 if s == t else 0 for s in range(len(forms_mods)))
        found = None
        for x in elems(ms):
            if tuple(ev(f, x, md) for f, md in forms_mods) == want:
                found = list(x)
                break
        if found is None:
            return None
        target.append(found)
    return target


def bracket(ms, cls, vforms, p):
    """The bracket's values on ker rho, keyed by the Q-image being zero or not."""
    vals = {}
    for x in elems(ms):
        if any(ev(f, x, m) for f, m in vforms):
            continue
        b = 1
        for d, form in cls:
            r = d // p
            v = ev(form, x, d)
            b += d * (v == 0) - r * ((p * v) % d == 0)
        vals.setdefault(b, 0)
        vals[b] += 1
    return vals


def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def class_entries(ms, qforms, vforms, p):
    out = []
    for d, c in classes(qforms, p):
        form = forms_of_class(c, qforms, ms, d)
        fm = [(form, d)] + [(f, m) for f, m in vforms]
        pre = preimages(ms, fm)
        assert pre is not None, (d, c)
        out.append((d // p, form, pre))
    return out


def data_lean(ms, qforms, vforms, p, name, indent="  "):
    """`def <name> : Fin J → ClsData := ![...]` for a row's classes."""
    ent = class_entries(ms, qforms, vforms, p)
    vA = [f for f, _ in vforms]
    lines = [f"/-- The {len(ent)} classes. -/",
             f"def {name} : Fin {len(ent)} → FibreBlock.ClsData := !["]
    for n, (r, form, pre) in enumerate(ent):
        sep = "," if n + 1 < len(ent) else "]"
        A = lean_list([lean_list(form)] + [lean_list(f) for f in vA])
        P = lean_list([lean_list(x) for x in pre])
        lines.append(f"{indent}⟨{r}, {A}, {P}⟩{sep}")
    return "\n".join(lines), len(ent)


def main():
    # demo: [3,3,45], Q = Z3 (x1) x Z9 (x3 mod 9), V = Z5 (x3 mod 5)
    ms = [3, 3, 45]
    qforms = [([1, 0, 0], 3), ([0, 0, 1], 9)]
    vforms = [([0, 0, 1], 5)]
    ent = class_entries(ms, qforms, vforms, 3)
    for r, form, pre in ent:
        print(r, form, pre)
    print(bracket(ms, [(r * 3, f) for r, f, _ in ent], vforms, 3))


if __name__ == "__main__" and len(sys.argv) == 1:
    main()


# --- row files -------------------------------------------------------------------------------

def rho_pre(ms, vforms):
    return preimages(ms, vforms)


MASS_ROWS = [
    # id, ms, U-forms (quotient Q = U, W = 1)
    ("N41269", [2, 2, 2, 48], [([1, 0, 0, 0], 2), ([0, 1, 0, 0], 2), ([0, 0, 1, 0], 2),
                               ([0, 0, 0, 1], 16)]),
    ("N41270", [2, 2, 4, 24], [([1, 0, 0, 0], 2), ([0, 1, 0, 0], 2), ([0, 0, 1, 0], 4),
                               ([0, 0, 0, 1], 8)]),
    ("N41272", [2, 4, 4, 12], [([1, 0, 0, 0], 2), ([0, 1, 0, 0], 4), ([0, 0, 1, 0], 4),
                               ([0, 0, 0, 1], 4)]),
    ("N41273", [2, 4, 48], [([1, 0, 0], 2), ([0, 1, 0], 4), ([0, 0, 1], 16)]),
    ("N41276", [4, 4, 24], [([1, 0, 0], 4), ([0, 1, 0], 4), ([0, 0, 1], 8)]),
]

MASS_HEAD = '''module

public import SignedDifferenceSets.FibreData

/-!
# Rule M1 rows: (384, 372, 308) on the five groups `G = U × ZMod 3`, `|U| = 128`

`n = 64`, `m = 8`, `V = ZMod 3` (`2 ≡ −1`), `s = ±344`, fibre sums `(112, 112, 120)`
(`s ≥ 0`), `μ = v − 2s + λ = 4`. The classes are all cyclic quotients of `U`; their bracket is
`128 [y = 0]` on `ker ρ` (`decide +kernel`). The special fibre of `1 − D` has mass `8 = m`, so a
difference occurs `≥ 8 > μ` times (`not_hasSDS_of_mass`). Generated by
`solver/fibreblock_rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.FibreRows.Mass

open FibreBlock

/-- `2` is self-conjugate on `ZMod 3`. -/
theorem selfConj_two : ∀ x : Grp [3], 2 ^ 1 • x = -x := by decide

theorem card_three : Fintype.card (Grp [3]) = 3 := ZMod.card 3

/-- (384, 372, 308): `s = 344`, `3 b + 8 ε = s` gives `b = 112`, `ε = 1`; `μ = 4`. -/
theorem arith (ms : List ℕ) [Fintype (Grp ms)] (hms : ms.prod = 384) :
    ∀ s b ε : ℤ, s ^ 2 = ((372 : ℕ) : ℤ) + 308 * ((Fintype.card (Grp ms) : ℤ) - 1) →
      (ε = 1 ∨ ε = -1) → (Fintype.card (Grp [3]) : ℤ) * b + ε * ((2 ^ 3 : ℕ) : ℤ) = s →
      0 ≤ s → b + ε * ((2 ^ 3 : ℕ) : ℤ) + ((2 ^ 3 : ℕ) : ℤ) = ((128 : ℕ) : ℤ) ∧
        (Fintype.card (Grp ms) : ℤ) - 2 * s + 308 < 2 ^ 3 := by
  intro s b ε hs hε hb hs0
  rw [Grp.card_eq, hms] at hs ⊢
  rw [card_three] at hb
  push_cast at hs hb ⊢
  have h : (s - 344) * (s + 344) = 0 := by nlinarith
  have hs' : s = 344 := by rcases mul_eq_zero.1 h with h | h <;> omega
  subst hs'
  rcases hε with rfl | rfl <;> omega
'''

MASS_ROW = '''
/-! ### {id}: no (384, 372, 308) SDS in {gname} -/

namespace {id}

{data}

/-- The classes pass their checks. -/
theorem ok : ∀ j, (data j).Ok {ms} 3 [] [{vA}] 2 := by decide +kernel

/-- {id}: no SDS (384, 372, 308) in `{gname}`. -/
theorem not_hasSDS : ¬ HasSDS ({gname}) 372 308 := by
  exact not_hasSDS_of_mass (ms := {ms}) (a := 3) (i := 1) (N := 128) data
    [{vA}] [{vP}] (by decide) (by decide) ok
    (by norm_num) (by norm_num) (by norm_num) selfConj_two (by norm_num) (by decide +kernel)
    (by rw [card_three]; exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
    (by rw [card_three]; norm_num)
    (c := 128) (by rw [Grp.card_eq, card_three]; rfl) (arith {ms} rfl)

end {id}
'''


def gname(ms):
    return " × ".join(f"ZMod {m}" for m in ms)


def emit_mass(path):
    out = [MASS_HEAD]
    for rid, ms, qf in MASS_ROWS:
        vf = [([0] * (len(ms) - 1) + [1], 3)]
        data, _ = data_lean(ms, qf, vf, 2, "data")
        vP = rho_pre(ms, vf)
        out.append(MASS_ROW.format(id=rid, gname=gname(ms), data=data, ms=lean_list(ms),
                                   vA=lean_list(vf[0][0]),
                                   vP=", ".join(lean_list(x) for x in vP)))
    out.append("\nend SignedDifferenceSets.FibreRows.Mass\n")
    open(path, "w", encoding="utf-8").write("".join(out))


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "mass":
    emit_mass(sys.argv[2])


BLOCK_ROWS = [
    # id, ms, k, lam, Q-forms (Q = ZMod 3 x ZMod 9 of U), V-forms
    ("N45732", [3, 3, 45], 88, 7, [([1, 0, 0], 3), ([0, 0, 1], 9)], [([0, 0, 1], 5)]),
    ("N45747", [3, 3, 45], 97, 16, [([1, 0, 0], 3), ([0, 0, 1], 9)], [([0, 0, 1], 5)]),
    ("N45734", [9, 45], 88, 7, [([1, 0], 3), ([0, 1], 9)], [([0, 1], 5)]),
    ("N45749", [9, 45], 97, 16, [([1, 0], 3), ([0, 1], 9)], [([0, 1], 5)]),
]

BLOCK_HEAD = '''module

public import SignedDifferenceSets.FibreData

/-!
# Rule B rows: (405, 88, 7) and (405, 97, 16) on `[3, 3, 45]` and `[9, 45]`

`U` the Sylow 3-part, `V = ZMod 5` (`3² ≡ −1`), `m = 9`. The seven classes of the quotient
`Q = ZMod 3 × ZMod 9` of `U` (four with `r = 1`, three with `r = 3`) have bracket
`27 [Q-image = 0]` on `ker ρ` (`decide +kernel`), so every fibre with `27 ∤ t_c` owns one of the
four order-3 classes (`not_hasSDS_of_blocking`). The fibre sums are `±(9, 9, 9, 9, 18)` resp.
`±(18, 18, 18, 18, 9)` (`s = ±54` resp. `±81`): five fibres, four classes. Generated by
`solver/fibreblock_rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.FibreRows.Blocking

open FibreBlock

/-- `3` is self-conjugate on `ZMod 5`. -/
theorem selfConj_three : ∀ x : Grp [5], 3 ^ 2 • x = -x := by decide

theorem card_five : Fintype.card (Grp [5]) = 5 := ZMod.card 5

/-- The arithmetic of a row `(405, k, λ)` with `s = ±S`: `5 b + 9 ε = s` puts `b` and `b + 9 ε`
off `27ℤ`. -/
theorem arith (ms : List ℕ) [Fintype (Grp ms)] (hms : ms.prod = 405) (k : ℕ) (lam S : ℤ)
    (hS : (k : ℤ) + lam * 404 = S ^ 2) (hS0 : 0 ≤ S)
    (hok : ∀ b ε : ℤ, (ε = 1 ∨ ε = -1) → (5 * b + ε * 9 = S ∨ 5 * b + ε * 9 = -S) →
      ¬ (27 : ℤ) ∣ b ∧ ¬ (27 : ℤ) ∣ b + ε * 9) :
    ∀ s b ε : ℤ, s ^ 2 = (k : ℤ) + lam * ((Fintype.card (Grp ms) : ℤ) - 1) →
      (ε = 1 ∨ ε = -1) → (Fintype.card (Grp [5]) : ℤ) * b + ε * ((3 ^ 2 : ℕ) : ℤ) = s →
      ¬ ((3 : ℕ) : ℤ) ^ (2 + 1) ∣ b ∧ ¬ ((3 : ℕ) : ℤ) ^ (2 + 1) ∣ b + ε * ((3 ^ 2 : ℕ) : ℤ) := by
  intro s b ε hs hε hb
  rw [Grp.card_eq, hms] at hs
  rw [card_five] at hb
  push_cast at hs hb ⊢
  have h : (s - S) * (s + S) = 0 := by nlinarith
  have hs' : s = S ∨ s = -S := by
    rcases mul_eq_zero.1 h with h | h
    · left; linarith
    · right; linarith
  exact hok b ε hε (by rcases hs' with rfl | rfl <;> [left; right] <;> linarith)
'''

BLOCK_ROW = '''
/-! ### {id}: no (405, {k}, {lam}) SDS in {gname} -/

namespace {id}

{data}

/-- The classes pass their checks. -/
theorem ok : ∀ j, (data j).Ok {ms} 5 [] [{vA}] 3 := by decide +kernel

/-- {id}: no SDS (405, {k}, {lam}) in `{gname}`. -/
theorem not_hasSDS : ¬ HasSDS ({gname}) {k} {lam} := by
  exact not_hasSDS_of_blocking (ms := {ms}) (p := 3) (a := 2) (i := 2) data
    [{vA}] [{vP}] (by decide) (by decide) ok (by decide +kernel)
    (by norm_num) (by norm_num) selfConj_three (by decide +kernel) (by decide +kernel)
    (by rw [card_five]; exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
    (by rw [card_five]; norm_num)
    (arith {ms} rfl {k} {lam} {S} (by norm_num) (by norm_num) fun b ε hε hb => by
      rcases hε with rfl | rfl <;> omega)

end {id}
'''


def emit_blocking(path):
    out = [BLOCK_HEAD]
    for rid, ms, k, lam, qf, vf in BLOCK_ROWS:
        data, _ = data_lean(ms, qf, vf, 3, "data")
        vP = rho_pre(ms, vf)
        S = math.isqrt(k + lam * 404)
        assert S * S == k + lam * 404
        out.append(BLOCK_ROW.format(id=rid, gname=gname(ms), data=data, ms=lean_list(ms),
                                    k=k, lam=lam, S=S, vA=lean_list(vf[0][0]),
                                    vP=", ".join(lean_list(x) for x in vP)))
    out.append("\nend SignedDifferenceSets.FibreRows.Blocking\n")
    open(path, "w", encoding="utf-8").write("".join(out))


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "blocking":
    emit_blocking(sys.argv[2])


COUNT_ROWS = [
    # id, ms, k, lam, U-forms (U = (ZMod 3)^3), V-forms, i (3^i = -1 on V), s
    ("N11457", [3, 6, 12], 165, 84, [([1, 0, 0], 3), ([0, 1, 0], 3), ([0, 0, 1], 3)],
     [([0, 1, 0], 2), ([0, 0, 1], 4)], 1, 135),
    ("N11459", [6, 6, 6], 165, 84, [([1, 0, 0], 3), ([0, 1, 0], 3), ([0, 0, 1], 3)],
     [([1, 0, 0], 2), ([0, 1, 0], 2), ([0, 0, 1], 2)], 1, 135),
    ("N19345", [3, 3, 30], 189, 108, [([1, 0, 0], 3), ([0, 1, 0], 3), ([0, 0, 1], 3)],
     [([0, 0, 1], 10)], 2, 171),
]

COUNT_HEAD = '''module

public import SignedDifferenceSets.FibreData
public import SignedDifferenceSets.FibreCount

/-!
# Rule Z2 rows on `U = (ZMod 3)³`: (216, 165, 84) and (270, 189, 108)

`m = 9`, thirteen classes of order `3`, bracket `27 [y = 0]` on `ker ρ` (`decide +kernel`),
fibre sums `18` (plain) and `9` (special) for `s ≥ 0`. `false_of_count3`: a plain fibre owns one
class, the special one at most three, so `13 ≤ (|V| − 1) + 3` fails (`|V| = 8`, resp. `10`).
N11457 (`[3, 6, 12]`), N11459 (`[6, 6, 6]`), N19345 (`[3, 3, 30]`). Generated by
`solver/fibreblock_rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.FibreRows.Count

open FibreBlock Finset

/-- `false_of_count3` on a row given as data, with `s ≥ 0` through `−D`. -/
theorem not_hasSDS_of_count3 {ms : List ℕ} {v : ℕ} {vs : List ℕ} [Fintype (Grp ms)]
    [Fintype (Grp (v :: vs))] {k : ℕ} {lam : ℤ} {i : ℕ} (data : Fin 13 → ClsData)
    (vA Pρ : List (List ℕ))
    (hρ : MapOk ms (v :: vs) vA) (hρs : SurjCert ms (v :: vs) vA Pρ)
    (hok : ∀ j, (data j).Ok ms v vs vA 3) (hr1 : ∀ j, (data j).r = 1)
    (hn : (k : ℤ) - lam = (3 : ℕ) ^ (2 * 2)) (hi : 0 < i)
    (hc : ∀ x : Grp (v :: vs), 3 ^ i • x = -x)
    (hId : ∀ y, linMap ms (v :: vs) vA hρ y = 0 →
      bracket (fun j => (data j).toCls (hok j)) y = 27 * if y = 0 then 1 else 0)
    (hcop : IsCoprime (Fintype.card (Grp (v :: vs)) : ℤ) ((3 ^ 2 : ℕ) : ℤ))
    (hV : 2 ≤ Fintype.card (Grp (v :: vs)))
    (hcardρ : Fintype.card (Grp ms) = 27 * Fintype.card (Grp (v :: vs)))
    (hJ : Fintype.card (Grp (v :: vs)) + 2 < 13)
    (harith : ∀ s b ε : ℤ, s ^ 2 = k + lam * ((Fintype.card (Grp ms) : ℤ) - 1) →
      (ε = 1 ∨ ε = -1) → (Fintype.card (Grp (v :: vs)) : ℤ) * b + ε * ((3 ^ 2 : ℕ) : ℤ) = s →
      0 ≤ s → b = 18 ∧ ε = -1) :
    ¬ HasSDS (Grp ms) k lam := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hρs' := linMap_surjective hρ hρs
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → 0 ≤ ∑ x, (D x : ℤ) → False := by
    intro D hD hs0
    obtain ⟨b, c₀, ε, hε, ht, hs⟩ := rigid_fibres_data (p := 3) (a := 2) hD hρ hρs hn hi hc
      hcop hV
    obtain ⟨rfl, rfl⟩ := harith _ b ε hD.sum_sq hε hs hs0
    refine false_of_count3 hD hn hi hc (fun j => (data j).toCls (hok j)) hr1
      (fun j => linMap_surjective (hok j).1 (hok j).2.1) (linMap ms (v :: vs) vA hρ)
      (fun j y => linMap_snd (hok j).1 hρ (hok j).2.2.2.1 y) hId (fun j z => ?_)
      (fun c => card_fibre_eq hρs' hcardρ c) c₀ (fun c => ?_) hJ
    · have : NeZero ((data j).r * 3) := ⟨by rw [hr1 j]; norm_num⟩
      refine card_fibre_eq (linMap_surjective (hok j).1 (hok j).2.1) ?_ z
      rw [hcardρ, Fintype.card_prod, ZMod.card, hr1 j]
      ring
    · rw [ht c]
      split_ifs <;> norm_num
  rintro ⟨D, hD⟩
  rcases le_or_gt 0 (∑ x, (D x : ℤ)) with h | h
  · exact key D hD h
  · refine key _ hD.neg ?_
    simp only [SignType.coe_neg, sum_neg_distrib]
    linarith
'''

COUNT_ROW = '''
/-! ### {id}: no ({v}, {k}, {lam}) SDS in {gname} -/

namespace {id}

{data}

/-- The classes pass their checks. -/
theorem ok : ∀ j, (data j).Ok {ms} {v0} {vs} [{vA}] 3 := by
  decide +kernel

/-- {id}: no SDS ({v}, {k}, {lam}) in `{gname}`. -/
theorem not_hasSDS : ¬ HasSDS ({gname}) {k} {lam} := by
  exact not_hasSDS_of_count3 (ms := {ms}) (i := {i}) data
    [{vA}]
    [{vP}]
    (by decide) (by decide) ok (by decide) (by norm_num) (by norm_num) (by decide)
    (by decide +kernel) (by rw [Grp.card_eq]; exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
    (by rw [Grp.card_eq]; decide) (by rw [Grp.card_eq, Grp.card_eq]; rfl)
    (by rw [Grp.card_eq]; decide)
    (fun s b ε hs hε hb hs0 => by
      rw [Grp.card_eq] at hs hb
      norm_num at hs hb
      have h : (s - {s}) * (s + {s}) = 0 := by nlinarith
      have hs' : s = {s} := by rcases mul_eq_zero.1 h with h | h <;> omega
      subst hs'
      rcases hε with rfl | rfl <;> omega)

end {id}
'''


def emit_count(path):
    out = [COUNT_HEAD]
    for rid, ms, k, lam, qf, vf, i, s in COUNT_ROWS:
        data, n = data_lean(ms, qf, vf, 3, "data")
        assert n == 13
        br = bracket(ms, [(3, f) for _, f, _ in class_entries(ms, qf, vf, 3)], vf, 3)
        assert br == {27: 1, 0: 26}, br
        vP = rho_pre(ms, vf)
        vms = [m for _, m in vf]
        v = 1
        for m in ms:
            v *= m
        out.append(COUNT_ROW.format(id=rid, gname=gname(ms), data=data, ms=lean_list(ms),
                                    v=v, k=k, lam=lam, i=i, s=s, v0=vms[0],
                                    vs=lean_list(vms[1:]),
                                    vA=", ".join(lean_list(f) for f, _ in vf),
                                    vP=", ".join(lean_list(x) for x in vP)))
    out.append("\nend SignedDifferenceSets.FibreRows.Count\n")
    open(path, "w", encoding="utf-8").write("".join(out))


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "count":
    emit_count(sys.argv[2])


PARITY_ROWS = [
    # id, ms, U-forms (U of order 243), V-form (mod 2)
    ("N67177", [3, 3, 3, 3, 6], [([1, 0, 0, 0, 0], 3), ([0, 1, 0, 0, 0], 3), ([0, 0, 1, 0, 0], 3),
                                 ([0, 0, 0, 1, 0], 3), ([0, 0, 0, 0, 1], 3)], [0, 0, 0, 0, 1]),
    ("N67178", [3, 3, 3, 18], [([1, 0, 0, 0], 3), ([0, 1, 0, 0], 3), ([0, 0, 1, 0], 3),
                               ([0, 0, 0, 1], 9)], [0, 0, 0, 1]),
    ("N67179", [3, 3, 54], [([1, 0, 0], 3), ([0, 1, 0], 3), ([0, 0, 1], 27)], [0, 0, 1]),
    ("N67180", [3, 9, 18], [([1, 0, 0], 3), ([0, 1, 0], 9), ([0, 0, 1], 9)], [0, 0, 1]),
    ("N67182", [9, 54], [([1, 0], 9), ([0, 1], 27)], [0, 1]),
]

PARITY_ROW = '''module

public import SignedDifferenceSets.FibreRows.ParityData

/-!
# {id}: no (486, 481, 400) SDS in `{gname}`

Rule Z2 by parity (`FibreParity.lean`): the {n} classes of the Sylow 3-part `U` (order 243) over
`V = ZMod 2` have bracket `243 [y = 0]` on `ker ρ` (`decide +kernel`). Generated by
`solver/fibreblock_rows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.FibreRows.Parity.{id}

open FibreBlock

{data}

/-- The classes pass their checks. -/
theorem ok : ∀ j, (data j).Ok {ms} 2 [] [{vA}] 3 := by decide +kernel

theorem mapOk : MapOk {ms} [2] [{vA}] := by decide

/-- The bracket identity at `y`. -/
def BrAt (y : Grp {ms}) : Prop :=
  linMap {ms} [2] [{vA}] mapOk y = 0 →
    bracket (fun j => (data j).toCls (ok j)) y = 243 * if y = 0 then 1 else 0

instance : DecidablePred BrAt := fun y => by unfold BrAt; infer_instance

{slices}
/-- The bracket identity on `ker ρ`, from the slices. -/
theorem br : ∀ y, BrAt y := by
{combine}

/-- {id}: no SDS (486, 481, 400) in `{gname}`. -/
theorem not_hasSDS : ¬ HasSDS ({gname}) 481 400 :=
  not_hasSDS_of_parity243 (ms := {ms}) data [{vA}] [{vP}]
    mapOk (by decide) ok br (by norm_num) (by rw [Grp.card_eq]; rfl)

end SignedDifferenceSets.FibreRows.Parity.{id}
'''


def wrap_or(terms):
    """`t1 ∨ t2 ∨ …`, broken into lines of at most 90 characters."""
    lines, cur = [], ""
    for t in terms:
        piece = t if not cur else " ∨ " + t
        if len(cur) + len(piece) > 88:
            lines.append(cur + " ∨")
            cur = t
        else:
            cur += piece
    lines.append(cur)
    return (chr(10) + "    ").join(lines)


def slices_lean(ms):
    """Slice theorems over the first coordinate (and the second when there are three or more)."""
    m1 = ms[0]
    two = len(ms) >= 3
    m2 = ms[1] if two else 1
    out = []
    out.append(f"theorem cover1 : ∀ y : Grp {lean_list(ms)},"+chr(10)+"    " +
               wrap_or([f"y.1 = {a}" for a in range(m1)]) + " := by"+chr(10)+"  decide +kernel")
    if two:
        out.append(f"theorem cover2 : ∀ y : Grp {lean_list(ms)},"+chr(10)+"    " +
                   wrap_or([f"y.2.1 = {b}" for b in range(m2)]) + " := by"+chr(10)+"  decide +kernel")
    for a in range(m1):
        for b in range(m2):
            cond = f"y.1 = {a} → y.2.1 = {b} → " if two else f"y.1 = {a} → "
            out.append(f"theorem br_{a}_{b} : ∀ y : Grp {lean_list(ms)}, {cond}BrAt y := by\n"
                       f"  decide +kernel")
    comb = ["  intro y"]
    pat1 = " | ".join("h1" for _ in range(m1))
    if two:
        pat2 = " | ".join("h2" for _ in range(m2))
        comb.append(f"  rcases cover1 y with {pat1} <;>"+chr(10)+f"    rcases cover2 y with {pat2}")
        for a in range(m1):
            for b in range(m2):
                comb.append(f"  · exact br_{a}_{b} y h1 h2")
    else:
        comb.append(f"  rcases cover1 y with {pat1}")
        for a in range(m1):
            comb.append(f"  · exact br_{a}_0 y h1")
    return "\n\n".join(out) + "\n", "\n".join(comb)


def emit_parity(outdir):
    for rid, ms, qf, vform in PARITY_ROWS:
        vf = [(vform, 2)]
        data, n = data_lean(ms, qf, vf, 3, "data")
        ent = class_entries(ms, qf, vf, 3)
        br = bracket(ms, [(r * 3, f) for r, f, _ in ent], vf, 3)
        assert br == {243: 1, 0: 242}, (rid, br)
        vP = rho_pre(ms, vf)
        sl, comb = slices_lean(ms)
        txt = PARITY_ROW.format(id=rid, gname=gname(ms), data=data, ms=lean_list(ms), n=n,
                                vA=lean_list(vform), vP=", ".join(lean_list(x) for x in vP),
                                slices=sl, combine=comb)
        open(f"{outdir}/{rid}.lean", "w", encoding="utf-8").write(txt)
        print(rid, n)


if __name__ == "__main__" and len(sys.argv) > 1 and sys.argv[1] == "parity":
    emit_parity(sys.argv[2])
