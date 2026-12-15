module

public import SignedDifferenceSets.General.RdsFold

/-!
# Tests for the fold of a relative difference set (`General/RdsFold.lean`)

- The affine RDS `(13, 2, 9, 3)` in `ZMod 26` relative to `{0, 13}` (trace-one elements of
  `GF(27)`, as exponents of a primitive element): the theorem applies, and the parity character
  gives `χ(R) = −3`, `χ(R)² = 9 = |R|`.
- `m` odd is needed: the affine RDS `(4, 2, 3, 1)` `{1, 3, 4}` in `ZMod 8` relative to `{0, 4}`
  has `|R| = 3`, not a square; the parity is trivial on `{0, 4}`.
- The four entries `(469, n, 208, 92/n)`, `n = 2, 4, 46, 92`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralRdsFold

open SignedDifferenceSets.General

/-- The RDS `(13, 2, 9, 3)` in `ZMod 26`. -/
def r26 : Finset (ZMod 26) := {5, 8, 15, 17, 19, 20, 23, 24, 25}

/-- Its forbidden subgroup, of order `2`. -/
def n26 : Finset (ZMod 26) := {0, 13}

theorem isRDS_r26 : IsRDS r26 n26 3 := by
  unfold IsRDS IsSubgroupSet r26 n26; decide +kernel

/-- The parity character of `ZMod 26`. -/
def parity26 : ZMod 26 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 26) (ZMod 2)).toAddMonoidHom

example : IsSquare r26.card :=
  IsRDS.isSquare_card_of_cyclic (m := 13) (n := 2) (by decide) (by decide) isRDS_r26 (by decide)

example : (∑ x ∈ r26, sgn parity26 x) ^ 2 = r26.card :=
  IsRDS.sum_sgn_sq isRDS_r26 (u := 13) (by decide) (by decide +kernel)

-- The value itself, by the kernel: `χ(R) = −3`.
example : ∑ x ∈ r26, sgn parity26 x = -3 := by
  unfold r26 sgn parity26; decide +kernel

/-- The RDS `(4, 2, 3, 1)` in `ZMod 8`. -/
def r8 : Finset (ZMod 8) := {1, 3, 4}

/-- Its forbidden subgroup `{0, 4}`. -/
def n8 : Finset (ZMod 8) := {0, 4}

/-- With `m = 4` even the conclusion fails: an RDS with `|R| = 3`. -/
example : IsRDS r8 n8 1 ∧ ¬ IsSquare r8.card := by
  refine ⟨by unfold IsRDS IsSubgroupSet r8 n8; decide +kernel, ?_⟩
  rw [show r8.card = 3 by decide]
  rintro ⟨r, hr⟩
  have : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

-- The four entries of Gordon's table.
example (R N : Finset (ZMod (469 * 2))) (hR : R.card = 208) (hN : N.card = 2) :
    ¬ IsRDS R N 46 := not_isRDS_469 (by decide) hR hN
example (R N : Finset (ZMod (469 * 4))) (hR : R.card = 208) (hN : N.card = 4) :
    ¬ IsRDS R N 23 := not_isRDS_469 (by decide) hR hN
example (R N : Finset (ZMod (469 * 46))) (hR : R.card = 208) (hN : N.card = 46) :
    ¬ IsRDS R N 2 := not_isRDS_469 (by decide) hR hN
example (R N : Finset (ZMod (469 * 92))) (hR : R.card = 208) (hN : N.card = 92) :
    ¬ IsRDS R N 1 := not_isRDS_469 (by decide) hR hN

end SignedDifferenceSets.Tests.GeneralRdsFold
