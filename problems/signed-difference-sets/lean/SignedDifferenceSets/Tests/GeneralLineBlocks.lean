module

public import SignedDifferenceSets.General.LineBlocks
public import SignedDifferenceSets.Tests.LineBlocks

/-!
# Tests for the formula for `k` in thm. lineblocks (`General/LineBlocks.lean`)

Control: the `(50, 29, 4)` SDS `D50` on `ZMod 5 × ZMod 10` (`Tests/LineBlocks.lean`; `p = 5`,
`V = ZMod 2`). Every hypothesis holds with the six classes of `data50`. With its fibre sums
`5 · (1, 2)` the conclusion leaves `(b, ε, y₀) = (1, 1, 1)` or `(2, −1, 0)` (as `|V| = 2`), and
both give `k = 29 = 25 + 2 b² + 2 ε b`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralLineBlocks

open SignedDifferenceSets.FibreBlock SignedDifferenceSets.Tests.LineBlocks

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- On the control: `(b, ε, y₀) = (1, 1, 1)` or `(2, −1, 0)`, and `29 = 25 + 2 b² + 2 ε b`. -/
example : ∃ b ε : ℤ, ∃ y₀ : Grp [2], ((b = 1 ∧ ε = 1 ∧ y₀ = 1) ∨ (b = 2 ∧ ε = -1 ∧ y₀ = 0)) ∧
    (29 : ℤ) = 5 ^ 2 + 2 * b ^ 2 + 2 * ε * b := by
  obtain ⟨b, ε, y₀, -, hT, hk⟩ := General.IsSDS.k_eq_of_lineBlocks (p := 5) (i := 1)
    (by decide) isSDS_D50 (by norm_num) one_pos selfConj50 (fun j => (data50 j).toCls (ok50 j))
    (fun j => by fin_cases j <;> rfl) (fun j => linMap_surjective _ (ok50 j).2.1) ρ50
    (fun j y => linMap_snd (ok50 j).1 (by decide : MapOk [5, 10] [2] [[0, 1]]) (ok50 j).2.2.2.1 y)
    (by unfold Function.Surjective; decide +kernel) bracket50 (by simp)
    (by simp)
  refine ⟨b, ε, y₀, ?_, ?_⟩
  · have h0 := hT 0
    have h1 := hT 1
    rw [fibre_sums50.1] at h0
    rw [fibre_sums50.2] at h1
    have hy : ∀ y : Grp [2], y = 0 ∨ y = 1 := by decide
    rcases hy y₀ with rfl | rfl
    · rw [ite_eq_left rfl] at h0
      rw [ite_eq_right (by decide)] at h1
      right
      refine ⟨by omega, by omega, rfl⟩
    · rw [ite_eq_right (by decide)] at h0
      rw [ite_eq_left rfl] at h1
      left
      refine ⟨by omega, by omega, rfl⟩
  · have h2 : (Fintype.card (Grp [2]) : ℤ) = 2 := by simp
    rw [h2] at hk
    push_cast at hk
    linarith

end SignedDifferenceSets.Tests.GeneralLineBlocks
