module

public import SignedDifferenceSets.SliceWeights

/-!
# Tests for rule W (`SliceWeights.lean`)

Controls: the known sets O108 (39, 30, 3), O70 (111, 66, 17) and O447 (273, 84, 3), split as
`ZMod 3 × ZMod m`, have slices with weights passing `okK` (`scratch/w19/g3w/control.py`);
the W search on their parameters finds a leaf it cannot kill (`= false`): it is not vacuous;
`WRow` refuses them (`3² ∣ n` or `3 ∤ n`). Broken rows are refused: wrong `s`, a `t` of even
order, a prime not dividing `n`, `p ∣ m`. A row as a term closes the file.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.SliceWeights

open SliceW

set_option maxRecDepth 100000

/-- O108's parameters: the search does not kill them. -/
example : wSearch 3 13 30 3 1 12 = false := by decide +kernel

/-- O70's and O447's parameters: the search does not kill them. -/
example : wSearch 3 37 66 17 1 44 = false := by decide +kernel

example : wSearch 3 91 84 3 1 30 = false := by decide +kernel

/-- O108, O70 (`n = 49`, `3 ∤ n`) and O447 have no row. -/
example : ¬ WRow 3 13 30 3 1 1 12 := by decide +kernel

example : ¬ WRow 3 37 66 17 1 1 44 := by decide +kernel

example : ¬ WRow 3 91 84 3 1 1 30 := by decide +kernel

/-- N478 (55, 31, 11): wrong `s`, `t = 2` of even order mod 5, `p = 11 ∤ n`, `p = 5 ∣ m`. -/
example : ¬ WRow 5 11 31 11 1 1 26 := by decide +kernel

example : ¬ WRow 5 11 31 11 2 4 25 := by decide +kernel

example : ¬ WRow 11 5 31 11 1 1 25 := by decide +kernel

example : ¬ WRow 5 10 31 11 1 1 25 := by decide +kernel

/-- N478's row data and search hold. -/
example : WRow 5 11 31 11 1 1 25 ∧ wSearch 5 11 31 11 1 25 = true := by decide +kernel

/-- Admissible weights for `|z| = 3` on 13 points mod 3 (`13 κ ≡ 9`, `κ` odd): 3 and 9, not 5. -/
example : okK 3 13 3 3 = true ∧ okK 3 13 3 9 = true ∧ okK 3 13 3 5 = false := by
  decide +kernel

/-- A row as a term. -/
theorem n478 : ¬ HasSDS (ZMod 55) 31 11 :=
  not_hasSDS_of_wRow (p := 5) (m := 11) (t := 1) (r := 1) (s := 25) (by simp)
    (by decide +kernel) (by decide +kernel)

end SignedDifferenceSets.Tests.SliceWeights
