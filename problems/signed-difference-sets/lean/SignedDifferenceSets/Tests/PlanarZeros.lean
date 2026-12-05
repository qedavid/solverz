module

public import SignedDifferenceSets.PlanarZeros

/-!
# Tests for planar zeros (PZ)

Control: O2 (CW(7, 4) in `C₇`: `−[0] + [1] + [2] + [4]`, `d = 3`) meets every PZ hypothesis but
`3 ∤ d` (`PZHyp` holds, `PZRow` fails); C8 at equality applies to it (`zeros_autocorr`: its zero
set `{3, 5, 6}` is planar). Also refused, sets existing: `(13, 9, 6)` (`2 ∉ M_Z`: `3` has order 3
mod 13) and `(21, 16, 12)` in `C₂₁` (no `j < 6` with `x ↦ 2^j x` of order 3 without fixed
points). Broken certificates for N32169 are refused (`j = 1`; a wrong inverse `b`); the rows'
certificates hold.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

/-- O2: CW(7, 4), `−[0] + [1] + [2] + [4]` in `ZMod 7`. -/
def pzO2 (x : ZMod 7) : SignType :=
  if x = 0 then -1 else if x ∈ ([1, 2, 4] : List (ZMod 7)) then 1 else 0

theorem pzO2_isSDS : IsSDS 4 0 pzO2 := by unfold IsSDS; decide +kernel

-- C8 at equality: the zero set of O2 is planar
example (g : ZMod 7) :
    ∑ h, (if pzO2 h = 0 then (1 : ℤ) else 0) * (if pzO2 (h + g) = 0 then 1 else 0) =
      (if g = 0 then ((Fintype.card (ZMod 7) - 4 : ℕ) : ℤ) - 1 else 0) + 1 :=
  pzO2_isSDS.zeros_autocorr (by decide) (by decide) (by decide) g

-- O2 meets every hypothesis but `3 ∤ d`
example : PZHyp [7] 4 0 1 1 := by decide +kernel
example : ¬ PZRow [7] 4 0 1 1 := by decide +kernel

-- refused: `(13, 9, 6)` with `j = 4`, `b = 7` (only `2 ∈ M_Z` fails)
example : (13 - 9) % 3 ≠ 0 ∧ ¬ PZHyp [13] 9 6 4 7 := by decide +kernel

-- refused: `(21, 16, 12)` in `C₂₁`, every `j < 6`, `b < 21`
example : ∀ j < 6, ∀ b < 21, ¬ PZRow [21] 16 12 j b := by decide +kernel

-- refused: N32169 with `j = 1` (`2^3 ≠ 1` mod 49) and with `b = 21`
example : ¬ PZRow [7, 49] 324 128 1 1 := by decide +kernel
example : ¬ PZRow [7, 49] 324 128 7 21 := by decide +kernel

-- the rows' certificates hold
example : PZRow [7, 7, 7] 324 128 1 1 := by decide +kernel
example : PZRow [7, 49] 324 128 7 22 := by decide +kernel
example : PZRow [7, 7, 7] 324 176 1 1 := by decide +kernel

end SignedDifferenceSets.Tests
