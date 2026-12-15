module

public import SignedDifferenceSets.OrbitImage

/-!
# Tests for `OrbitImage` (rule F2)

Controls: the known sets N157 (35, 19, 3) on `ZMod 35` and N31 (20, 11, 2) on `ZMod 20`
(`gcd(v, n) = 1`, `M ≠ 1`): `F2Row` holds and `f2Check` is false on every proper quotient and on
two-level chains (the rule spares them). Refusals: a non-multiplier `t`, a chain level that is
not a quotient, a chain whose coarse level is not below the next.
-/

@[expose] public section

namespace SignedDifferenceSets.OrbitImage.Tests

example : F2Row [35] 19 3 11 [2] 2 [1] := by decide +kernel

example : f2Check [35] 19 3 11 2 [[5]] = false := by decide +kernel

example : f2Check [35] 19 3 11 2 [[7]] = false := by decide +kernel

example : F2Row [20] 11 2 7 [3] 3 [1] := by decide +kernel

example : f2Check [20] 11 2 7 3 [[2]] = false := by decide +kernel

example : f2Check [20] 11 2 7 3 [[4]] = false := by decide +kernel

example : f2Check [20] 11 2 7 3 [[5]] = false := by decide +kernel

example : f2Check [20] 11 2 7 3 [[10]] = false := by decide +kernel

example : f2Check [20] 11 2 7 3 [[2], [4]] = false := by decide +kernel

example : f2Check [20] 11 2 7 3 [[5], [10]] = false := by decide +kernel

/-- Refused: `t = 3` is not a power of `2` mod 35. -/
example : ¬ F2Row [35] 19 3 11 [2] 3 [1] := by decide +kernel

/-- Refused: `[3]` is not a quotient of `ZMod 35`. -/
example : f2Check [35] 19 3 11 2 [[3]] = false := by decide +kernel

/-- Refused: `[5]` is not below `[7]`. -/
example : f2Check [35] 19 3 11 2 [[5], [7]] = false := by decide +kernel

/-- Refused: an empty chain. -/
example : f2Check [35] 19 3 11 2 [] = false := by decide +kernel

end SignedDifferenceSets.OrbitImage.Tests
