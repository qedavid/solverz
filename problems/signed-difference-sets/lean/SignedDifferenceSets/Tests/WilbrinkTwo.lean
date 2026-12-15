module

public import SignedDifferenceSets.WilbrinkTwo
public import SignedDifferenceSets.Answer.N12056

/-!
# Tests for Wilbrink at p = 2 (W2)

Controls: O1 (`(7, 3, 1)` in `C₇`) and O75 (`(223, 112, 54)` in `C₂₂₃`, signed, `n = 58`) meet
W2's hypotheses (`W2Hyp`); `wilbrink_two_of_hyp` applies to their sets and `W2Row` refuses them
(`2k = v ± 1`). Broken inputs are refused, each an existing row or set: `2 ∉ M` (N116,
`(31, 19, 9)`), `4 ∣ n` (N982, CW(73, 64)), `gcd(v, n) > 1` (O500, `(343, 99, 1)` in
`C₇ × C₄₉`, `k` off `(v ± 1)/2`), `n` odd. N31865's certificate holds.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

/-- O1: `{0, 1, 3}` in `ZMod 7`. -/
def w2O1 (x : ZMod 7) : SignType := if x ∈ ([0, 1, 3] : List (ZMod 7)) then 1 else 0

theorem w2O1_isSDS : IsSDS 3 1 w2O1 := by unfold IsSDS; decide +kernel

-- O1 meets the hypotheses; W2 applies and agrees (`2k + 1 = v`); the row predicate refuses it
example : W2Hyp [7] 3 1 := by decide +kernel
example : 2 * 3 + 1 = [7].prod ∨ 2 * 3 = [7].prod + 1 :=
  IsSDS.wilbrink_two_of_hyp (ms := [7]) w2O1_isSDS (by decide +kernel)
example : ¬ W2Row [7] 3 1 := by decide +kernel

-- O75 (signed, `−1` at `0`) meets the hypotheses; W2 applies (`2k = v + 1`)
example : W2Hyp [223] 112 54 := by decide +kernel
example : 2 * 112 + 1 = [223].prod ∨ 2 * 112 = [223].prod + 1 :=
  IsSDS.wilbrink_two_of_hyp (ms := [223]) Answer.N12056.isSDS (by decide +kernel)
example : ¬ W2Row [223] 112 54 := by decide +kernel

-- refused: `2 ∉ M` (N116 exists: `5` has order 3 mod 31)
example : ¬ W2Hyp [31] 19 9 := by decide +kernel
-- refused: `4 ∣ n` (N982, CW(73, 64), exists)
example : ¬ W2Hyp [73] 64 0 := by decide +kernel
-- refused: `gcd(v, n) = 49` (O500 exists, `k = 99`)
example : ¬ W2Hyp [7, 49] 99 1 := by decide +kernel
-- refused: `n = 105` odd
example : ¬ W2Hyp [7, 7, 7] 186 81 := by decide +kernel

-- N31865: the certificate holds
example : W2Row [7, 7, 7] 187 81 := by decide +kernel

end SignedDifferenceSets.Tests
