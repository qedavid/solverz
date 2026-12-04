module

public import SignedDifferenceSets.FullWeightRows.Part01

/-!
# Tests for `k = v − 1` (G6 angle D, R76)

`exists` controls: the Paley sets `(p, p − 1, −1)` for `p = 5, 13` (`β/4` odd with `2t = v − 1`)
and `p = 17` (`β/4` even), `p = 29` must pass D2's check; the Golay set `(243, 242, 161)` on `Z₃⁵`
(N15234) lies outside D3, whose hypothesis `3y ≠ 0` fails for every `y` there. A broken input is
refused: D3 with an element of order 3.
-/

@[expose] public section

namespace SignedDifferenceSets.FullWeightTests

/-- D2's check on a row `(v, k, λ)` (the hypothesis of `not_hasSDS_of_d2_row`). -/
def D2Check (v k : ℕ) (lam : ℤ) : Prop :=
  ∀ t : ℕ, t ≤ v → ((v : ℤ) - 1 - 2 * t) ^ 2 = k + lam * (v - 1) →
    ¬ (2 : ℤ) ∣ (lam - v + 2 + 4 * t) / 4 ∧ 2 * t ≠ v - 1

instance (v k : ℕ) (lam : ℤ) : Decidable (D2Check v k lam) := by
  unfold D2Check; infer_instance

-- the rows D2 kills
example : D2Check 81 80 19 := by decide
example : D2Check 301 300 47 := by decide +kernel

-- `exists` controls: Paley sets pass
example : ¬ D2Check 5 4 (-1) := by decide
example : ¬ D2Check 13 12 (-1) := by decide
example : ¬ D2Check 17 16 (-1) := by decide

-- the Golay set's group has exponent 3: D3 does not apply there
example : ∀ x : Grp [3, 3, 3, 3, 3], 3 • x = 0 := Grp.nsmul_eq_zero _ (by decide)

example : ¬ D2Check 29 28 (-1) := by decide

-- broken input: an element of order 3 in `Z₃² × Z₂₇`
example : ¬ (3 • Grp.ofList [3, 3, 27] [1, 0, 0] ≠ 0) := by decide +kernel

end SignedDifferenceSets.FullWeightTests
