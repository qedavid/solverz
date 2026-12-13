module

public import SignedDifferenceSets.General.ArasuMa

/-!
# Tests for thm. signedam in general form (`General/ArasuMa.lean`)

`exists_x0` applies to the rows `ArasuMa` closes with a certificate, now without one:

- N6452, `(165, 84, 3)` on `ZMod (3 * 55)` (`p = 3`, `n = 81`, `81 / 3 = 27 ≡ 3 mod 4`; `55` is
  odd, so the twist condition is empty): its `X₀` is refused by the search (`false_of_x0`, `s = 9`).
- N60343, `(462, 165, 44)` on `ZMod (11 * 42)` (`p = 11`, `n = 121`): the twist `δ = 21` is seen
  by `x = 21` (`21 · 21 = 21`, of order `2`), and `λ = 44 < 158 = 2n − 2w`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralArasuMa

open SignedDifferenceSets.General SignedDifferenceSets.ArasuMa

set_option maxRecDepth 100000

instance : NeZero (3 * 55) := ⟨by norm_num⟩

instance : NeZero (11 * 42) := ⟨by norm_num⟩

/-- On `ℤ₅₅` no `δ ≠ 0` has `2 δ = 0`. -/
theorem twists55 : ∀ δ : ZMod 55, δ ≠ 0 → (3 - 1) • δ = 0 →
    ∃ x : ZMod 55, 4 • x = 0 ∧ addOrderOf (x * δ) = 2 := by
  have h : ∀ δ : ZMod 55, δ ≠ 0 → (3 - 1) • δ = 0 → False := by decide
  exact fun δ hδ h2 => (h δ hδ h2).elim

/-- On `ℤ₄₂` the only twist is `δ = 21`, seen by `x = 21`. -/
theorem twists42 : ∀ δ : ZMod 42, δ ≠ 0 → (11 - 1) • δ = 0 →
    ∃ x : ZMod 42, 4 • x = 0 ∧ addOrderOf (x * δ) = 2 := by
  have h21 : ∀ δ : ZMod 42, δ ≠ 0 → (11 - 1) • δ = 0 → δ = 21 := by decide
  intro δ hδ h10
  rw [h21 δ hδ h10]
  exact ⟨21, by decide, addOrderOf_eq_prime (by decide) (by decide)⟩

/-- N6452: no SDS `(165, 84, 3)` on `ZMod (3 * 55)`, through `exists_x0` and the `X₀` search. -/
example : ¬ HasSDS (ZMod (3 * 55)) 84 3 := by
  rintro ⟨D, hD⟩
  obtain ⟨X, -, -, hb, hX, -, -⟩ := exists_x0 (p := 3) (w := 55) (e := 4) Nat.prime_three
    (by norm_num) (by norm_num) (by norm_num) twists55 hD
  exact false_of_x0 (w := 55) (n := 3 ^ 4) (e := 4) Nat.prime_three (by norm_num) rfl (s := 9)
    (by norm_num) (by decide +kernel) (by decide +kernel) hb fun g => by rw [hX g, Nat.cast_pow]

/-- N60343: no SDS `(462, 165, 44)` on `ZMod (11 * 42)`, through `λ ≥ 2n − 2w` (`p ≥ 11`). -/
example : ¬ HasSDS (ZMod (11 * 42)) 165 44 := by
  rintro ⟨D, hD⟩
  obtain ⟨-, -, -, -, -, -, hbound⟩ := exists_x0 (p := 11) (w := 42) (e := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) twists42 hD
  have h := hbound le_rfl
  norm_num at h

end SignedDifferenceSets.Tests.GeneralArasuMa
