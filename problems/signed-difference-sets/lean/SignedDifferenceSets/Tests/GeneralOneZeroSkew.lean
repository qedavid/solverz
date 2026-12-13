module

public import SignedDifferenceSets.General.OneZeroSkew

/-!
# Tests for one zero and `n ≡ 3 (mod 4)` (`General/OneZeroSkew.lean`)

- The Legendre symbol on `ZMod 7`, an SDS `(7, 6, −1)` with `n = 7`: the theorem gives `7` odd
  and `leg7 (−x) = −leg7 x` at its zero `0`.
- `v ≥ 2` is needed: on `ZMod 1` the zero function is an SDS `(1, 0, −3)`, `n = 3`, `λ ≠ −1`.
- `n ≡ 3 (mod 4)` is needed: `G − [0]` on `ZMod 5`, an SDS `(5, 4, 3)` with `n = 1`, is not skew.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralOneZeroSkew

open SignedDifferenceSets.General

/-- The Legendre symbol modulo `7`. -/
def leg7 (x : ZMod 7) : SignType :=
  if x = 0 then 0 else if x = 1 ∨ x = 2 ∨ x = 4 then 1 else -1

theorem isSDS_leg7 : IsSDS (Fintype.card (ZMod 7) - 1) (-1) leg7 := by
  rw [ZMod.card]; unfold IsSDS; decide

/-- The theorem on `leg7`: `7` is odd and `leg7 (−x) = −leg7 x`. -/
example : Odd 7 ∧ ∀ x : ZMod 7, leg7 (-x) = -leg7 x := by
  obtain ⟨h1, -, h3⟩ := General.IsSDS.skew_of_oneZero isSDS_leg7 (by rw [ZMod.card]; norm_num)
    (by rw [ZMod.card]; norm_num)
  rw [ZMod.card] at h1
  exact ⟨h1, fun x => by simpa using h3 0 (by decide) x⟩

/-- `v ≥ 2` is needed: `(1, 0, −3)` on `ZMod 1` has `n = 3`, and `λ = −3`. -/
example : IsSDS (Fintype.card (ZMod 1) - 1) (-3) (fun _ : ZMod 1 => 0) ∧
    ((Fintype.card (ZMod 1) : ℤ) - 1 - (-3)) % 4 = 3 := by
  rw [ZMod.card]
  exact ⟨by unfold IsSDS; decide, by norm_num⟩

/-- `G − [0]` on `ZMod 5`. -/
def minus0 (x : ZMod 5) : SignType := if x = 0 then 0 else 1

/-- `n ≡ 3 (mod 4)` is needed: `minus0` is an SDS `(5, 4, 3)` (`n = 1`) and not skew. -/
example : IsSDS 4 3 minus0 ∧ minus0 (-1) ≠ -minus0 1 :=
  ⟨by unfold IsSDS; decide, by decide⟩

end SignedDifferenceSets.Tests.GeneralOneZeroSkew
