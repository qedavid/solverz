module

public import SignedDifferenceSets.MultiplierPartial

/-!
# Tests for MF (`MultiplierPartial.lean`)

The `exists` control O448 ((285, 213, 17) in C₂₈₅, N21455) meets MF's hypotheses on `ZMod 95`
(`n₁ = 49`, `t = 7`), but the coset search on its quotient `ZMod 19` finds its coset sums, so the
rule does not kill it. On `ZMod 7`, `S = −[0] + {1, 2, 4}` has `S S^(−1) = 4`, `Σ S = 2`, `S ≥ −1`
and is no point mass: `PointMass` fails at `L = 1`, the point-mass search refuses it, and accepts
`L = 0`. `MFRow` refuses a `t` that is no power of `n₁`'s prime and an `L` below the complement
bound.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.MultiplierPartial

open MF

set_option maxRecDepth 100000

/-- O448's row: MF's hypotheses hold on `ZMod 95`, the search quotient `ZMod 19`. -/
example : MFRow [285] [95] [19] 3 15 213 17 49 9 7 2 71 := by decide +kernel

example : pointSearch [95] 2 9 (mfM 213 17 49) = true := by decide +kernel

/-- The coset search on `ZMod 19` finds O448's coset sums: no kill. -/
example : cosetSearch [19] 15 213 17 7 71 = false := by decide +kernel

/-- `−[0] + {1, 2, 4}` on `ZMod 7`. -/
def s7 : ZMod 7 → ℤ := ![-1, 1, 1, 0, 1, 0, 0]

example : ¬ PointMass (ZMod 7) 2 1 := by
  intro h
  obtain ⟨g, hg⟩ := h s7 (by decide) (by decide) (by decide)
  have h' := hg g
  rw [ite_eq_left rfl] at h'
  revert h'
  fin_cases g <;> decide

example : pointSearch [7] 2 1 2 = false := by decide +kernel

example : pointSearch [7] 2 0 2 = true := by decide +kernel

/-- N3475 with `t = 3`, no power of 37 on `ZMod 127`: refused. -/
example : ¬ MFRow [127] [127] [127] 1 1 99 25 37 1 3 2 57 := by decide +kernel

/-- N3475 with `L = 0` below the bound `⌊38 / 37⌋ = 1`: refused. -/
example : ¬ MFRow [127] [127] [127] 1 1 99 25 37 0 37 2 57 := by decide +kernel

/-- N3475's row is accepted. -/
example : MFRow [127] [127] [127] 1 1 99 25 37 1 37 2 57 := by decide +kernel

end SignedDifferenceSets.Tests.MultiplierPartial
