module

public import SignedDifferenceSets.RuleDJoint

/-!
# Tests for rule D with the joined columns (R85)

The column list `cols` holds a valid column and refuses a wrong mean; a wrong `s` is refused.
(O290's control, `jointCheck 5 2 9 105 5 35 80 = false`, holds in the python mirror
`scratch/w19/r85/ruled_x0.py` but its kernel search exceeds the memory budget.)
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.RuleDJoint

open SignedDifferenceSets.RuleD

/-- The column `(5, 0, 0, 0, 0)` of mean `1` is enumerated, `(5, 5, 0, 0, 0)` is not. -/
theorem cols_ok : [5, 0, 0, 0, 0] ∈ cols 5 1 ∧ [5, 5, 0, 0, 0] ∉ cols 5 1 := by decide +kernel

/-- Broken: `jointCheck` refuses a wrong `s`. -/
theorem joint_bad_s : jointCheck 5 2 9 169 69 124 80 = false := by decide +kernel

end SignedDifferenceSets.Tests.RuleDJoint
