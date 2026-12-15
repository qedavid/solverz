module

public import SignedDifferenceSets.RuleD

/-!
# Tests for rule D (R85), part 1

Controls: the rigid-`Δ` stored sets O21, O23, O62, O100, O115 (R85's `d_check.out`) do not fail
`ruleDCheck`; N12604's row passes it; broken inputs (wrong `s`, wrong total cost `C`) are refused;
`types 5 2` holds the tight column `(5, 5, 0, 0, 0)` (gain 3, cost 30) and no gain 4.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.RuleD

open SignedDifferenceSets.RuleD


/-- O21: (36, 11, 2), p = 3, m = 1, |W| = 4: not killed. -/
theorem ctl_o21 : ruleDCheck 3 1 4 11 2 9 6 = false := by decide +kernel

/-- O23: (45, 37, 1), p = 3, m = 2, |W| = 5: not killed. -/
theorem ctl_o23 : ruleDCheck 3 2 5 37 1 9 24 = false := by decide +kernel

/-- O62: (75, 26, 1), p = 5, m = 1, |W| = 3: not killed. -/
theorem ctl_o62 : ruleDCheck 5 1 3 26 1 10 20 = false := by decide +kernel

/-- O100: (18, 13, 4), p = 3, m = 1, |W| = 2: not killed. -/
theorem ctl_o100 : ruleDCheck 3 1 2 13 4 9 6 = false := by decide +kernel

/-- O115: (50, 29, 4), p = 5, m = 1, |W| = 2: not killed. -/
theorem ctl_o115 : ruleDCheck 5 1 2 29 4 15 20 = false := by decide +kernel

/-- The killed rows pass. -/
theorem kill_144 : ruleDCheck 5 2 9 144 44 100 80 = true := by decide +kernel

/-- Broken: `s` not a square root. -/
theorem bad_s : ruleDCheck 5 2 9 144 44 99 80 = false := by decide +kernel

/-- Broken: wrong total cost. -/
theorem bad_C : ruleDCheck 5 2 9 144 44 100 79 = false := by decide +kernel

/-- The tight column `(5, 5, 0, 0, 0)` at mean `2`: gain `3`, cost `30`. -/
theorem tight_col : (3, 30) ∈ types 5 2 := by decide +kernel

/-- No column of mean `2` has gain `4`. -/
theorem no_gain4 : (types 5 2).all (fun x => x.1 != 4) = true := by decide +kernel

end SignedDifferenceSets.Tests.RuleD
