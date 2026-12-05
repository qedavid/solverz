module

public import SignedDifferenceSets.General.BlockRules
public import SignedDifferenceSets.Tests.FibreBlock
public import SignedDifferenceSets.FibreRows.Mass

/-!
# Tests for prop. blockB and prop. blockM in general form (`General/BlockRules.lean`)

- `card_le_of_blocking`: on the `(18, 13, 4)` control `D18` (`Tests/FibreBlock.lean`; `p = 3`,
  `a = 1`, four classes with `r = 1`, bracket `9 [y = 0]`) the fibre sums are `6` and `3`, not
  divisible by `9`, and the conclusion is `|V| = 2 ≤ 4`.
- `le_of_mass`: it kills row N41269, `(384, 372, 308)` on `ℤ₂³ × ℤ₄₈` (39 classes with
  `r ∈ {1, 2, 4, 8}`, bracket `128 [y = 0]`), as `FibreBlock.not_hasSDS_of_mass` does: the
  special fibre of `1 − D` has mass `8` and `μ = 4 < 8`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralBlockRules

open Finset SignedDifferenceSets.FibreBlock SignedDifferenceSets.Tests.FibreBlock

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-! ### `card_le_of_blocking` -/

/-- The fibre sums of `D18` are `6` and `3`. -/
example : contract ρ18 D18 0 = 6 ∧ contract ρ18 D18 1 = 3 := by decide +kernel

/-- On `D18`: `|V| = 2 ≤ 4` classes with `r = 1`. -/
example : Fintype.card (Grp [2]) ≤ (univ.filter fun j => (cls18 j).r = 1).card :=
  General.card_le_of_blocking (p := 3) (a := 1) (i := 1) isSDS_D18 (by norm_num) one_pos
    (by decide) cls18 (fun j => ⟨0, by fin_cases j <;> rfl⟩)
    (fun j => linMap_surjective _ (ok18 j).2.1) ρ18
    (fun j y => linMap_snd (ok18 j).1 _ (ok18 j).2.2.2.1 y)
    (by unfold Function.Surjective; decide +kernel)
    (fun y hy => by rw [bracket18 y hy]; exact dvd_mul_of_dvd_left (by norm_num) _)
    (by decide +kernel)

/-! ### `le_of_mass` -/

open FibreRows.Mass FibreRows.Mass.N41269

theorem mapOk41269 : MapOk [2, 2, 2, 48] [3] [[0, 0, 0, 1]] := by decide

/-- N41269's `ρ` onto `V = ℤ₃`. -/
def ρ41269 : Grp [2, 2, 2, 48] →+ Grp [3] := linMap [2, 2, 2, 48] [3] [[0, 0, 0, 1]] mapOk41269

theorem bracket41269 : ∀ y, ρ41269 y = 0 →
    bracket (fun j => (data j).toCls (ok j)) y = 128 * if y = 0 then 1 else 0 := by
  decide +kernel

theorem pow41269 : ∀ j, ((data j).toCls (ok j)).r =
    2 ^ (if (data j).r = 1 then 0 else if (data j).r = 2 then 1 else if (data j).r = 4 then 2
      else 3) := by
  decide

/-- N41269 through `le_of_mass`. -/
example : ¬ HasSDS (Grp [2, 2, 2, 48]) 372 308 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hρs : SurjCert [2, 2, 2, 48] [3] [[0, 0, 0, 1]] [[0, 0, 0, 1]] := by decide
  have hρs' : Function.Surjective ρ41269 := linMap_surjective mapOk41269 hρs
  have hcard : Fintype.card (Grp [2, 2, 2, 48]) = 128 * Fintype.card (Grp [3]) := by
    rw [Grp.card_eq, card_three]; rfl
  have hU : (fibre ρ41269 0).card = 128 := card_fibre_eq hρs' hcard 0
  have hId : ∀ y, ρ41269 y = 0 → bracket (fun j => (data j).toCls (ok j)) y =
      (fibre ρ41269 0).card * if y = 0 then 1 else 0 := by
    rw [hU]
    push_cast
    exact bracket41269
  have key : ∀ D : Grp [2, 2, 2, 48] → SignType, IsSDS 372 308 D → 0 ≤ ∑ x, (D x : ℤ) →
      False := by
    intro D hD hs0
    obtain ⟨b, c₀, ε, hε, ht, hs⟩ := rigid_fibres_data (p := 2) (a := 3) (i := 1) hD
      mapOk41269 hρs (by norm_num) one_pos selfConj_two
      (by rw [card_three]; exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num))
      (by rw [card_three]; norm_num)
    have ht' : ∀ c, contract ρ41269 D c = b + if c = c₀ then ε * ((2 ^ 3 : ℕ) : ℤ) else 0 := ht
    obtain ⟨h1, h2⟩ := arith [2, 2, 2, 48] rfl _ b ε hD.sum_sq hε hs hs0
    have hF : ∑ x ∈ fibre ρ41269 c₀, (1 - (D x : ℤ)) = 2 ^ 3 := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      change ((fibre ρ41269 c₀).card : ℤ) - contract ρ41269 D c₀ = 2 ^ 3
      rw [card_fibre_eq hρs' hcard, ht' c₀, ite_eq_left rfl]
      push_cast at h1 ⊢
      linarith
    have := General.le_of_mass (a := 3) (i := 1) hD (by norm_num) (by norm_num) one_pos
      selfConj_two (fun j => (data j).toCls (ok j)) (fun j => ⟨_, pow41269 j⟩)
      (fun j => linMap_surjective _ (ok j).2.1) ρ41269
      (fun j y => linMap_snd (ok j).1 mapOk41269 (ok j).2.2.2.1 y) hId c₀ hF
    linarith
  rintro ⟨D, hD⟩
  rcases le_or_gt 0 (∑ x, (D x : ℤ)) with h | h
  · exact key D hD h
  · refine key _ hD.neg ?_
    simp only [SignType.coe_neg, sum_neg_distrib]
    linarith

end SignedDifferenceSets.Tests.GeneralBlockRules
