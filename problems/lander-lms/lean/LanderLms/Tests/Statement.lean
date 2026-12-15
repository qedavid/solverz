module

public import LanderLms.Statement

/-!
# Tests for the goal

The definition accepts known difference sets and rejects broken ones; the family's
parameters satisfy `k (k - 1) = λ (v - 1)`; the bound `t ≥ 3` matters, since `t = 1`
has an example.
-/

@[expose] public section

namespace LanderLms

/-- The `(7, 3, 1)` difference set `{1, 2, 4}` in `ℤ₇`. -/
example : IsDiffSet ({1, 2, 4} : Finset (ZMod 7)) 3 1 := by unfold IsDiffSet; decide

/-- A broken copy fails. -/
example : ¬ IsDiffSet ({1, 2, 3} : Finset (ZMod 7)) 3 1 := by unfold IsDiffSet; decide

/-- The wrong `λ` fails. -/
example : ¬ IsDiffSet ({1, 2, 4} : Finset (ZMod 7)) 3 2 := by unfold IsDiffSet; decide

/-- The definitions can be met: `t = 1, m = 1` gives `(16, 6, 2)`, and `ℤ₄ × ℤ₄` has one
(there `w = 8` is even, so the Sylow 2-subgroup is not `ℤ₂`; the goal starts at `t = 3`). -/
example : 2 * halfOrder 1 1 = 16 := by decide
example : IsDiffSet ({(0, 1), (0, 2), (0, 3), (1, 0), (2, 0), (3, 0)} : Finset (ZMod 4 × ZMod 4))
    (4 ^ 1 + 2 * 1) (2 * 1) := by unfold IsDiffSet; decide

/-- The biplane member `t = 3, m = 1`: `(2146, 66, 2)`. -/
example : 2 * halfOrder 3 1 = 2146 := by decide

/-- The member `t = 3, m = 63` is the complement of LMS family (ii), `(286, 96, 32)`:
`v = 9 · 2 ^ 5 - 2`, `k = 286 - 96`, `λ = 286 - 2 · 96 + 32`. -/
example : 2 * halfOrder 3 63 = 9 * 2 ^ 5 - 2 ∧ 4 ^ 3 + 2 * 63 = 286 - 96 ∧
    2 * 63 = 286 - 2 * 96 + 32 := by decide

/-- `k (k - 1) = λ (v - 1)` and `w` odd for every member with `t = 3`. -/
example : ∀ m ∈ Nat.divisors (4 ^ 3 - 1),
    (4 ^ 3 + 2 * m) * (4 ^ 3 + 2 * m - 1) = 2 * m * (2 * halfOrder 3 m - 1) ∧
      halfOrder 3 m % 2 = 1 := by decide

end LanderLms
