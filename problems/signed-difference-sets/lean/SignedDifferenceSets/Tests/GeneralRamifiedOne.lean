module

public import SignedDifferenceSets.General.RamifiedOne

/-!
# Tests for thm. ramified, last statement (`General/RamifiedOne.lean`)

- `E = G − 2[0]` on `ZMod 10`, an SDS `(10, 10, 6)`: `n = 4 = 2² · 1`, `q = 2 ∥ 10`, `v' = 5`,
  `t = 3 ≡ 2³ (mod 5)` and `v − 2s + λ = 10 − 16 + 6 = 0 < 2`. Every hypothesis holds, and the
  theorem gives a translate fixed by `x ↦ 3x`.
- The bound is in `s`, not `|s|`: for `−E` it reads `32 < 2`, false (Remark ramified covers `−E`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralRamifiedOne

open SignedDifferenceSets.General

/-- `E = G − 2[0]` on `ZMod 10`. -/
def e10 (x : ZMod 10) : SignType := if x = 0 then -1 else 1

theorem isSDS_e10 : IsSDS 10 6 e10 := by
  unfold IsSDS; decide

/-- The theorem at `q = 2`, `t = 3`: a translate of `E` is fixed by `x ↦ 3x`. -/
example : ∃ c : ZMod 10, ∀ x, e10 (3 • x + c) = e10 (x + c) := by
  obtain ⟨-, hc⟩ := General.exists_fixed_of_ramified_one isSDS_e10 (q := 2) (E := 2) (f := 3)
    (t := 3) (v' := 5) Nat.prime_two (n' := 1) (by norm_num) (by norm_num) (by rw [ZMod.card])
    (by norm_num) (by rw [ZMod.card]; norm_num) (by norm_num) (by rw [ZMod.card]; decide)
  exact hc

/-- The bound is in `s`: for `−E` it fails. -/
example : ¬ (Fintype.card (ZMod 10) : ℤ) - 2 * ∑ x, ((-e10 x : SignType) : ℤ) + 6 <
    (2 : ℤ) ^ (2 - 1) := by
  rw [ZMod.card]; decide

end SignedDifferenceSets.Tests.GeneralRamifiedOne
