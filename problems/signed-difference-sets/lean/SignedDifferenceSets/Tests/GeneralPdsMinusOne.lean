module

public import SignedDifferenceSets.General.PdsMinusOne

/-!
# Tests for Result rem:pds (`General/PdsMinusOne.lean`)

- The Paley set of squares in `ZMod 13`, a PDS `(13, 6, 2, 3)` with `λ − μ = −1`: the theorem
  gives the SDS `2P − G + [0]` with parameters `(13, 12, 13 − 24 + 12 − 2) = (13, 12, −1)`, and the
  kernel checks the same set directly.
- `λ − μ = −1` is needed: `{(1, 0)}` in `ZMod 2 × ZMod 2` is a PDS `(4, 1, 0, 0)`, and its
  `2P − G + [0]` has signed counts `2` at `(1, 0)` and `−2` at `(0, 1)`, so no `λ` fits.
-/

@[expose] public section

open scoped Pointwise

namespace SignedDifferenceSets.Tests.GeneralPdsMinusOne

open SignedDifferenceSets.General

/-- The nonzero squares of `ZMod 13`. -/
def paley13 : Finset (ZMod 13) := {1, 3, 4, 9, 10, 12}

theorem isPDS_paley13 : IsPDS paley13 2 3 := by
  unfold IsPDS paley13; decide +kernel

theorem card_paley13 : paley13.card = 6 := by decide

/-- The theorem on the Paley PDS: an SDS `(13, 12, −1)`. -/
theorem isSDS_paley13 : IsSDS 12 (-1) (twoPMinusG paley13) := by
  have h := IsPDS.isSDS_twoPMinusG isPDS_paley13 (by norm_num)
  rw [ZMod.card, card_paley13] at h
  norm_num at h
  exact h

-- The same set, checked directly by the kernel.
example : IsSDS 12 (-1) (twoPMinusG paley13) := by
  unfold IsSDS twoPMinusG paley13; decide +kernel

/-- A PDS with `λ − μ = 0`. -/
def single : Finset (ZMod 2 × ZMod 2) := {(1, 0)}

theorem isPDS_single : IsPDS single 0 0 := by
  unfold IsPDS single; decide +kernel

/-- Without `λ − μ = −1` the conclusion fails: `2P − G + [0]` is an SDS for no `λ`. -/
example : ¬ ∃ lam : ℤ, IsSDS 3 lam (twoPMinusG single) := by
  rintro ⟨lam, -, h⟩
  have h1 : ∑ x, (twoPMinusG single x : ℤ) * (twoPMinusG single (x + (1, 0)) : ℤ) = 2 := by
    unfold twoPMinusG single; decide +kernel
  have h2 : ∑ x, (twoPMinusG single x : ℤ) * (twoPMinusG single (x + (0, 1)) : ℤ) = -2 := by
    unfold twoPMinusG single; decide +kernel
  rw [h (1, 0) (by decide)] at h1
  rw [h (0, 1) (by decide)] at h2
  omega

end SignedDifferenceSets.Tests.GeneralPdsMinusOne
