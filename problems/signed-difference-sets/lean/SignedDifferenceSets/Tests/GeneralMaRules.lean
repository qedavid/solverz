module

public import SignedDifferenceSets.General.MaRules

/-!
# Tests for prop. macomb, cor. mod8 and thm. block in general form (`General/MaRules.lean`)

- `ma_comb`: on `G = (ℤ₅ × ℤ₁₃) × ℤ₃ ≅ ℤ₁₉₅` with `H = ℤ₅ × ℤ₁₃` (`p = 5`, `J = 0`,
  `5² ≡ −1 mod 13`, `c = 3`) and `q = 2` (`2⁶ ≡ −1 mod 65`, `2² ∣ 100`) it kills
  `(195, 115, 15)` (row N9200: `5 · 2 > 6`), which Ma alone (`qs = ∅`, `5 ≤ 6`) does not. On
  `D = (1, 1, 1, −1)`, an SDS `(4, 4, 0)` on `ℤ₄`, it gives `2 ≤ 2`: the bound is attained.
- `ma_mod8`: it holds on `(1, 1, 1, −1)` and kills `(4, 3, −1)` on `ℤ₄` (`s = 0`, `8 ∤ −2`).
- `block`: on `(1, 1, 1, −1)` (`n = 2²`, `a = 1`), `p a − S = (0, 2, 0, −2)`; the clause holds
  exactly for `(h₀, η) = (3, 1)` and `(1, −1)` (for `p = 2`, `(P − 2)[h₀] = [h₀ + 2] − [h₀]`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralMaRules

open SignedDifferenceSets.General

instance : NeZero (2 ^ 1 * 2) := ⟨by norm_num⟩

instance : NeZero (5 ^ 0 * 5) := ⟨by norm_num⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ### `ma_comb` -/

/-- `H = ℤ₅ × ℤ₁₃` (`p = 5`, `J = 0`, `K = ℤ₁₃`). -/
abbrev H65 := ZMod (5 ^ 0 * 5) × ZMod 13

/-- `G = H × ℤ₃ ≅ ℤ₁₉₅`, mapped onto `H` with fibres of size `c = 3`. -/
abbrev G195 := H65 × ZMod 3

theorem card_G195 : Fintype.card G195 = 3 * Fintype.card H65 := by
  rw [Fintype.card_prod, ZMod.card 3, mul_comm]

/-- Row N9200: `(195, 115, 15)` is killed with `q = 2`. -/
example : ¬ HasSDS G195 115 15 := by
  rintro ⟨D, hD⟩
  have h := ma_comb (p := 5) (J := 0) (i := 2) (b := 1) (c := 3)
    (φ := AddMonoidHom.fst H65 (ZMod 3)) Prod.fst_surjective card_G195 two_pos (by decide)
    (by norm_num) (by norm_num) hD {2} (fun _ => 1) fun q hq => by
      rw [Finset.mem_singleton] at hq
      subst hq
      refine ⟨Nat.prime_two, by rw [Fintype.card_prod, ZMod.card, ZMod.card]; norm_num,
        ⟨6, by norm_num, by decide +kernel⟩, by norm_num⟩
  norm_num at h

/-- Without `q`, Ma's bound `5 ≤ 2c = 6` does not kill it. -/
example : 5 ^ 1 * ∏ q ∈ (∅ : Finset ℕ), q ^ 1 ≤ 2 * 3 := by norm_num

/-- `H = ℤ₄ = ZMod (2^1 * 2) × ZMod 1`. -/
abbrev H := ZMod (2 ^ 1 * 2) × ZMod 1

/-- `D = (1, 1, 1, −1)`. -/
def d (h : H) : SignType := if h.1 = 3 then -1 else 1

theorem isSDS_d : IsSDS 4 0 d := by
  unfold IsSDS
  decide

/-- On `(1, 1, 1, −1)`: `p^b = 2 ≤ 2 = 2c`, attained. -/
example : 2 ^ 1 * ∏ q ∈ (∅ : Finset ℕ), q ^ 0 ≤ 2 * 1 :=
  ma_comb (p := 2) (J := 1) (i := 1) (φ := AddMonoidHom.id H) Function.surjective_id
    (one_mul _).symm one_pos (fun _ => Subsingleton.elim _ _) (by norm_num) (by norm_num) isSDS_d
    ∅ (fun _ => 0) (by simp)

/-! ### `ma_mod8` -/

/-- On `(1, 1, 1, −1)`: `8 ∣ 2 · 2 − 4`. -/
example : (8 : ℤ) ∣ 2 * ∑ x, (d x : ℤ) - ((4 : ℕ) + 0 * (2 * ((1 : ℕ) : ℤ) - 1)) :=
  ma_mod8 (J := 1) (i := 1) (φ := AddMonoidHom.id H) Function.surjective_id (one_mul _).symm
    one_pos (fun _ => Subsingleton.elim _ _) (by norm_num) isSDS_d

/-- `(4, 3, −1)` on `ℤ₄`: `s² = 0`, and `8 ∤ 0 − (3 − 1)`. -/
example : ¬ HasSDS H 3 (-1) := by
  rintro ⟨D, hD⟩
  have h8 := ma_mod8 (J := 1) (i := 1) (c := 1) (φ := AddMonoidHom.id H) Function.surjective_id
    (one_mul _).symm one_pos (fun _ => Subsingleton.elim _ _) (by norm_num) hD
  have hs := hD.sum_sq
  have hcard : Fintype.card H = 4 := by rw [Fintype.card_prod, ZMod.card, ZMod.card]; norm_num
  rw [hcard] at hs
  have h0 : ∑ x, (D x : ℤ) = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by rw [hs]; norm_num)
  rw [h0] at h8
  omega

/-! ### `block` -/

/-- The clause of `block` at `(h₀, η)` on `(1, 1, 1, −1)`. -/
def Clause (h₀ : H) (η : ℤ) : Prop :=
  ∀ z : H, ((2 : ℕ) : ℤ) * contract (AddMonoidHom.id H) d z -
      ∑ t ∈ Finset.range 2,
        contract (AddMonoidHom.id H) d (z + t • (((2 ^ 1 : ℕ) : ZMod (2 ^ 1 * 2)), 0)) =
    ((2 : ℕ) : ℤ) ^ 1 * if 2 • (z - h₀) = 0 then η * (1 - (2 : ℕ) * if z = h₀ then 1 else 0)
      else 0

instance (h₀ : H) (η : ℤ) : Decidable (Clause h₀ η) := by unfold Clause; infer_instance

/-- The hypotheses of `block` hold. -/
example : ∃ h₀ η, (η = 1 ∨ η = -1) ∧ Clause h₀ η :=
  block (J := 1) (i := 1) (a := 1) (φ := AddMonoidHom.id H) Function.surjective_id one_pos
    (fun _ => Subsingleton.elim _ _) (by norm_num) isSDS_d

/-- `(3, 1)` meets the clause. -/
example : Clause (3, 0) 1 := by decide

/-- Only `(3, 1)` and `(1, −1)` meet it. -/
example (h₀ : H) (η : ℤ) (hη : η = 1 ∨ η = -1) (h : Clause h₀ η) :
    (h₀ = (3, 0) ∧ η = 1) ∨ (h₀ = (1, 0) ∧ η = -1) := by
  rcases hη with rfl | rfl <;> revert h₀ h <;> decide

end SignedDifferenceSets.Tests.GeneralMaRules
