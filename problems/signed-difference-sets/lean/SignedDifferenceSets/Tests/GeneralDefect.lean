module

public import SignedDifferenceSets.General.Defect

/-!
# Tests for thm. defectmult in general form (`General/Defect.lean`)

- `D = (1, 1, 1, −1)`, an SDS `(4, 4, 0)` on `ℤ₄`, `s = 2`: with `n₁ = 1`, `m = 4`, `t = 3`
  (`M(1, 4)` has no condition, `4 − 4 + 0 < 1`), `exists_fixed_of_defect` makes `3` a multiplier
  and fixes a translate. Its clauses force `g = 2 = 3 · 1 − 1` and `c ∈ {1, 3}`.
- `E = G − 2[0]`, an SDS `(5, 5, 1)` on `ℤ₅`, `n = 4`, `s = 3`: with `n₁ = 4`, `m = 1`, `t = 2`
  (`2 = 2¹`, `5 − 6 + 1 < 4`) it applies through the prime condition at `p = 2`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralDefect

open SignedDifferenceSets.General

/-- `D = (1, 1, 1, −1)` on `ℤ₄`. -/
def d (x : ZMod 4) : SignType := if x = 3 then -1 else 1

theorem isSDS_d : IsSDS 4 0 d := by
  unfold IsSDS
  decide

/-- The hypotheses hold at `n₁ = 1`, `t = 3`. -/
theorem defect_d : (∃ g : ZMod 4, (∃ x₀ : ZMod 4, g = 3 • x₀ - x₀) ∧ ∀ x, d x = d (3 • x - g)) ∧
    ∃ c : ZMod 4, ∀ x, d (3 • x + c) = d (x + c) :=
  exists_fixed_of_defect isSDS_d (n₁ := 1) (m := 4) (by norm_num) one_pos (by norm_num)
    isCoprime_one_right (by rw [ZMod.card]; norm_num)
    (fun _ hp h => (hp.not_dvd_one (Int.natCast_dvd.1 h)).elim)
    (by rw [ZMod.card, show ∑ x, (d x : ℤ) = 2 by decide]; norm_num)

/-- The multiplier clause holds only at `g = 2`. -/
example (g : ZMod 4) (h : ∀ x, d x = d (3 • x - g)) : g = 2 := by
  revert g
  decide

/-- The translates by `1` and `3`, and only they, are fixed by `x ↦ 3 x`. -/
example (c : ZMod 4) : (∀ x, d (3 • x + c) = d (x + c)) ↔ c = 1 ∨ c = 3 := by
  revert c
  decide

/-- `E = G − 2[0]` on `ℤ₅`. -/
def e (x : ZMod 5) : SignType := if x = 0 then -1 else 1

theorem isSDS_e : IsSDS 5 1 e := by
  unfold IsSDS
  decide

/-- The hypotheses hold at `n₁ = 4`, `t = 2`. -/
example : (∃ g : ZMod 5, (∃ x₀ : ZMod 5, g = 2 • x₀ - x₀) ∧ ∀ x, e x = e (2 • x - g)) ∧
    ∃ c : ZMod 5, ∀ x, e (2 • x + c) = e (x + c) :=
  exists_fixed_of_defect isSDS_e (n₁ := 4) (m := 1) (by norm_num) (by norm_num) one_pos
    (by rw [ZMod.card]; exact Int.isCoprime_iff_gcd_eq_one.2 rfl) (by rw [ZMod.card]; norm_num)
    (fun p hp h => by
      have h4 : p ∣ 4 := Int.natCast_dvd.1 h
      have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4))
      exact ⟨1, fun x => by rw [hp2, pow_one]⟩)
    (by rw [ZMod.card, show ∑ x, (e x : ℤ) = 3 by decide]; norm_num)

end SignedDifferenceSets.Tests.GeneralDefect
