module

public import SignedDifferenceSets.RuleD

/-!
# Tests for rule D (R85), part 2

Controls: the rigid-`Δ` stored sets O141, O143, O290 do not fail `ruleDCheck`; N12704's row
passes it. (The p = 7 and |W| = 25 sets are left out: their kernel lists recurse too deep.)
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.RuleDSets

open SignedDifferenceSets.RuleD

/-- O141: (100, 27, 2), p = 5, m = 1, |W| = 4: not killed. -/
theorem ctl_o141 : ruleDCheck 5 1 4 27 2 15 20 = false := by decide +kernel

/-- O143: (100, 31, 6), p = 5, m = 1, |W| = 4: not killed. -/
theorem ctl_o143 : ruleDCheck 5 1 4 31 6 25 20 = false := by decide +kernel

/-- O290: (225, 105, 5), p = 5, m = 2, |W| = 9: not killed. -/
theorem ctl_o290 : ruleDCheck 5 2 9 105 5 35 80 = false := by decide +kernel

theorem kill_193 : ruleDCheck 5 2 9 193 93 145 80 = true := by decide +kernel

end SignedDifferenceSets.Tests.RuleDSets
