module

public import SignedDifferenceSets.Multipliers.Basic
public import SignedDifferenceSets.Answer.N170
public import SignedDifferenceSets.Answer.N672

/-!
# C109: Johnsen's restrictions on `−1` as a multiplier, two counting ones fail for SDS

For an abelian `(v, k, λ)` difference set with `0 < λ < k < v − 1` and `−1` a multiplier,
Johnsen (1964) proves `v`, `λ` even (Thm 3.1), `k − λ = m²` with `m ∣ gcd(v, k, λ)` (Thm 3.4) and
`2 ^ s₁ ≥ k/λ + 1` (Thm 3.5), `s₁` the number of cyclic components of the Sylow `2`-subgroup;
`2 ^ s₁` is the number of `x` with `2 • x = 0` (his Cor 3.3), `twoTorsionCard`.
For a group of order `v`, `t = v − 1` acts as `−1`, so `IsMultiplier D (v − 1)` is `−1` a multiplier
(`exists_neg_of_isMultiplier`). Two SDS with `−1` a multiplier meet the parity conditions but not:
* O22 (`Answer.N170`, `(36, 11, 2)` in `C₆ × C₆`): `m = 3 ∤ gcd = 1`, and `2 ^ 2 < 11/2 + 1`;
* O26 (`Answer.N672`, `(64, 22, 6)` in `C₂² × C₄²`): `m = 4 ∤ gcd = 2`; the rank bound holds.
-/

@[expose] public section

namespace SignedDifferenceSets.Multipliers

/-- The number of `x` with `2 • x = 0`: `2 ^ s₁`, `s₁` the `2`-rank of `G`. -/
def twoTorsionCard (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℕ :=
  (Finset.univ.filter fun x : G => 2 • x = 0).card

/-- `t = |G| − 1` is `−1`: a multiplier `|G| − 1` gives `D x = D (−x − g)`. -/
theorem exists_neg_of_isMultiplier {G : Type*} [AddCommGroup G] [Fintype G] {D : G → SignType}
    (h : IsMultiplier D (Fintype.card G - 1)) : ∃ g : G, ∀ x, D x = D (-x - g) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun x => ?_⟩
  have hx : (Fintype.card G - 1) • x = -x := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel Fintype.card_pos,
      card_nsmul_eq_zero]
  rw [hg x, hx]

namespace Johnsen

namespace N170

open Answer.N170

/-- `(ZMod 6 × ZMod 6)` has order `36`. -/
theorem card_eq : Fintype.card (ZMod 6 × ZMod 6) = 36 := by
  simp only [Fintype.card_prod, ZMod.card]

set_option maxRecDepth 100000 in
/-- `−1` is a multiplier of O22: `D x = D (35 x + (4, 2))`, element number `26`. -/
theorem isMultiplier_card_sub_one : IsMultiplier sds (Fintype.card (ZMod 6 × ZMod 6) - 1) := by
  rw [card_eq]
  exact isMultiplier_of_allTo (P := plus) (N := minus) (h := 26) (by decide) (by decide +kernel)

/-- `D x = D (−x − g)` for some `g` (here `g = (2, 4)`). -/
theorem exists_neg : ∃ g : ZMod 6 × ZMod 6, ∀ x, sds x = sds (-x - g) :=
  exists_neg_of_isMultiplier isMultiplier_card_sub_one

/-- Johnsen's hypotheses and parity conditions hold: `0 < λ < k < v − 1`, `v`, `λ` even. -/
theorem hypotheses : 0 < 2 ∧ 2 < 11 ∧ 11 < Fintype.card (ZMod 6 × ZMod 6) - 1 ∧
    2 ∣ Fintype.card (ZMod 6 × ZMod 6) ∧ 2 ∣ 2 := by
  rw [card_eq]; decide

/-- Thm 3.4 fails: `k − λ = 9 = 3 ²` but `3 ∤ gcd(36, 11, 2) = 1`. -/
theorem not_dvd_gcd :
    11 - 2 = 3 ^ 2 ∧ ¬ 3 ∣ Nat.gcd (Fintype.card (ZMod 6 × ZMod 6)) (Nat.gcd 11 2) := by
  rw [card_eq]; decide

/-- `C₆ × C₆ = C₂² × C₃²`: `s₁ = 2`, so the Sylow `2`-subgroup is not cyclic. -/
theorem twoTorsionCard_eq : twoTorsionCard (ZMod 6 × ZMod 6) = 2 ^ 2 := by
  decide +kernel

/-- Thm 3.5 fails: `2 ^ s₁ < k/λ + 1`, i.e. `2 ^ s₁ · λ < k + λ`: `4 · 2 < 11 + 2`. -/
theorem rank_bound_fails : twoTorsionCard (ZMod 6 × ZMod 6) * 2 < 11 + 2 := by
  rw [twoTorsionCard_eq]; decide

/-- O22: an SDS with `−1` a multiplier for which Thm 3.4 and Thm 3.5 fail. -/
theorem counterexample : IsSDS 11 2 sds ∧ (∃ g, ∀ x, sds x = sds (-x - g)) ∧
    ¬ 3 ∣ Nat.gcd (Fintype.card (ZMod 6 × ZMod 6)) (Nat.gcd 11 2) ∧
    twoTorsionCard (ZMod 6 × ZMod 6) * 2 < 11 + 2 :=
  ⟨isSDS, exists_neg, not_dvd_gcd.2, rank_bound_fails⟩

end N170

namespace N672

open Answer.N672

/-- `(ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4)` has order `64`. -/
theorem card_eq : Fintype.card (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4) = 64 := by
  simp only [Fintype.card_prod, ZMod.card]

set_option maxRecDepth 100000 in
/-- `−1` is a multiplier of O26: `D x = D (63 x)`, `D` is symmetric. -/
theorem isMultiplier_card_sub_one :
    IsMultiplier sds (Fintype.card (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4) - 1) := by
  rw [card_eq]
  exact isMultiplier_of_allTo (P := plus) (N := minus) (h := 0) (by decide) (by decide +kernel)

/-- `D x = D (−x − g)` for some `g` (here `g = 0`). -/
theorem exists_neg : ∃ g : ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4, ∀ x, sds x = sds (-x - g) :=
  exists_neg_of_isMultiplier isMultiplier_card_sub_one

/-- Johnsen's hypotheses and parity conditions hold: `0 < λ < k < v − 1`, `v`, `λ` even. -/
theorem hypotheses : 0 < 6 ∧ 6 < 22 ∧ 22 < Fintype.card (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4) - 1 ∧
    2 ∣ Fintype.card (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4) ∧ 2 ∣ 6 := by
  rw [card_eq]; decide

/-- Thm 3.4 fails: `k − λ = 16 = 4 ²` but `4 ∤ gcd(64, 22, 6) = 2`. -/
theorem not_dvd_gcd : 22 - 6 = 4 ^ 2 ∧
    ¬ 4 ∣ Nat.gcd (Fintype.card (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4)) (Nat.gcd 22 6) := by
  rw [card_eq]; decide

/-- `s₁ = 4`: the Sylow `2`-subgroup is the whole group, not cyclic. -/
theorem twoTorsionCard_eq : twoTorsionCard (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4) = 2 ^ 4 := by
  decide +kernel

/-- Thm 3.5 holds here: `2 ^ s₁ · λ ≥ k + λ`, `16 · 6 ≥ 22 + 6`. -/
theorem rank_bound_holds : 22 + 6 ≤ twoTorsionCard (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4) * 6 := by
  rw [twoTorsionCard_eq]; decide

/-- O26: an SDS with `−1` a multiplier for which Thm 3.4 fails and Thm 3.5 holds. -/
theorem counterexample : IsSDS 22 6 sds ∧ (∃ g, ∀ x, sds x = sds (-x - g)) ∧
    ¬ 4 ∣ Nat.gcd (Fintype.card (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4)) (Nat.gcd 22 6) ∧
    22 + 6 ≤ twoTorsionCard (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4) * 6 :=
  ⟨isSDS, exists_neg, not_dvd_gcd.2, rank_bound_holds⟩

end N672

end Johnsen

end SignedDifferenceSets.Multipliers
