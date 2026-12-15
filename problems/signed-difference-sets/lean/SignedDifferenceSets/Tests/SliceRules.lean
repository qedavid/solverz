module

public import SignedDifferenceSets.G3Rows.Part01

/-!
# Tests for the slice lemma S and rule P (family G3)

No integer function of the shape is known (R77, Findings 6 and 8), so the controls check the
decomposition, the use of the rule on a row, and that rows violating a hypothesis are refused.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.SliceRules

open Slice

/-- The decomposition gives `V` of order `m`. -/
example : Nat.card (killedBy (ZMod 3 × ZMod 21) 9) = 9 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact (exists_addEquiv_zmod_prod (G := ZMod 3 × ZMod 21) (p := 7) (m := 9) (by simp)
    (by norm_num)).2

/-- A row of P, used as a term. -/
example : ¬ HasSDS (ZMod 77) 45 1 := G3Rows.n1110_not_hasSDS

/-- The known set O214 (155, 130, 5) has `p = 5 ∣ n` but `p² ∣ n`: hypothesis `p ∥ n` fails. -/
example : (5 : ℤ) ^ 2 ∣ (130 : ℕ) - (5 : ℤ) := by decide

/-- The known set O447 (273, 84, 3) has `3² ∣ n = 81`, and `p ≥ m + 2` fails for `p = 3`. -/
example : (3 : ℤ) ^ 2 ∣ (84 : ℕ) - (3 : ℤ) ∧ ¬ (91 + 2 ≤ 3) := by decide

/-- A wrong prime is refused: N1110 with `p = 7` (`m = 11`) breaks `p ≥ m + 2`. -/
example : ¬ (11 + 2 ≤ 7) := by decide

end SignedDifferenceSets.Tests.SliceRules
