module

public import SignedDifferenceSets.RuleDFast

/-!
# Tests for `RuleDFast`

Control: the stored set O290, an SDS (225, 105, 5) on `(ZMod 5 × ZMod 5) × W`, `|W| = 9`. For
`Σ D = 35`, `ε₀ = -1` (`d₀ = 1`, `d₁ = -1`) and `Σ D = -35`, `ε₀ = 1`, the options at the special
coset (`ctlA`, `ctlB`: `opts 5 2 9 80 (±1) (∓1)` as computed by the generator's mirror; the
kernel check of that equality is too heavy for a test) admit a choice of the six directions'
columns, and `fsearch` finds one (`= false`). Broken inputs are refused: entry bounds that do
not hold (`entOK`, `bndOK`); the range test rejects a digit above its window.
-/

@[expose] public section

namespace SignedDifferenceSets.RuleD.Tests

/-- O290's options at the special coset, `Σ D = 35` / `-35`. -/
def ctlA : List (ℤ × List ℤ) :=
  [(1, [-5, 0, 0, 0, 0]), (-1, [-5, 0, 0, 0, 0]), (1, [0, -5, 0, 0, 0]), (-1, [0, -5, 0, 0, 0]),
    (1, [0, 0, -5, 0, 0]), (-1, [0, 0, -5, 0, 0]), (1, [0, 0, 0, -5, 0]), (-1, [0, 0, 0, -5, 0]),
    (1, [0, 0, 0, 0, -5]), (-1, [0, 0, 0, 0, -5]), (1, [-4, -4, 1, 1, 1]),
    (1, [-4, 1, -4, 1, 1]), (1, [-4, 1, 1, -4, 1]), (1, [-4, 1, 1, 1, -4]),
    (1, [1, -4, -4, 1, 1]), (1, [1, -4, 1, -4, 1]), (1, [1, -4, 1, 1, -4]),
    (1, [1, 1, -4, -4, 1]), (1, [1, 1, -4, 1, -4]), (1, [1, 1, 1, -4, -4]),
    (-1, [-3, -3, -3, 2, 2]), (-1, [-3, -3, 2, -3, 2]), (-1, [-3, -3, 2, 2, -3]),
    (-1, [-3, 2, -3, -3, 2]), (-1, [-3, 2, -3, 2, -3]), (-1, [-3, 2, 2, -3, -3]),
    (-1, [2, -3, -3, -3, 2]), (-1, [2, -3, -3, 2, -3]), (-1, [2, -3, 2, -3, -3]),
    (-1, [2, 2, -3, -3, -3]), (1, [-2, -2, -2, -2, 3]), (-1, [-2, -2, -2, -2, 3]),
    (1, [-2, -2, -2, 3, -2]), (-1, [-2, -2, -2, 3, -2]), (1, [-2, -2, 3, -2, -2]),
    (-1, [-2, -2, 3, -2, -2]), (1, [-2, 3, -2, -2, -2]), (-1, [-2, 3, -2, -2, -2]),
    (1, [3, -2, -2, -2, -2]), (-1, [3, -2, -2, -2, -2]), (1, [-1, -1, -1, -1, -1]),
    (-1, [-1, -1, -1, -1, -1])]

/-- `Σ D = -35`. -/
def ctlB : List (ℤ × List ℤ) :=
  [(1, [0, 0, 0, 0, 5]), (-1, [0, 0, 0, 0, 5]), (1, [0, 0, 0, 5, 0]), (-1, [0, 0, 0, 5, 0]),
    (1, [0, 0, 5, 0, 0]), (-1, [0, 0, 5, 0, 0]), (1, [0, 5, 0, 0, 0]), (-1, [0, 5, 0, 0, 0]),
    (1, [5, 0, 0, 0, 0]), (-1, [5, 0, 0, 0, 0]), (1, [1, 1, 1, 1, 1]), (-1, [1, 1, 1, 1, 1]),
    (1, [-3, 2, 2, 2, 2]), (-1, [-3, 2, 2, 2, 2]), (1, [2, -3, 2, 2, 2]), (-1, [2, -3, 2, 2, 2]),
    (1, [2, 2, -3, 2, 2]), (-1, [2, 2, -3, 2, 2]), (1, [2, 2, 2, -3, 2]), (-1, [2, 2, 2, -3, 2]),
    (1, [2, 2, 2, 2, -3]), (-1, [2, 2, 2, 2, -3]), (1, [-2, -2, 3, 3, 3]),
    (1, [-2, 3, -2, 3, 3]), (1, [-2, 3, 3, -2, 3]), (1, [-2, 3, 3, 3, -2]),
    (1, [3, -2, -2, 3, 3]), (1, [3, -2, 3, -2, 3]), (1, [3, -2, 3, 3, -2]),
    (1, [3, 3, -2, -2, 3]), (1, [3, 3, -2, 3, -2]), (1, [3, 3, 3, -2, -2]),
    (-1, [-1, -1, -1, 4, 4]), (-1, [-1, -1, 4, -1, 4]), (-1, [-1, -1, 4, 4, -1]),
    (-1, [-1, 4, -1, -1, 4]), (-1, [-1, 4, -1, 4, -1]), (-1, [-1, 4, 4, -1, -1]),
    (-1, [4, -1, -1, -1, 4]), (-1, [4, -1, -1, 4, -1]), (-1, [4, -1, 4, -1, -1]),
    (-1, [4, 4, -1, -1, -1])]

/-- O290, `Σ D = 35`: a choice exists. -/
example : fsearch 5 2 6 35 (-1) (-5) 3 (tbl 5 (2 ^ (6 + 1)) ctlA) 0 0 0 = false := by
  decide +kernel

/-- O290, `Σ D = -35`: a choice exists. -/
example : fsearch 5 2 6 (-35) 1 (-3) 5 (tbl 5 (2 ^ (6 + 1)) ctlB) 0 0 0 = false := by
  decide +kernel

/-- The entries of `ctlA` lie in `[-5, 3]`, not in `[-5, 2]` or `[-4, 3]`. -/
example : entOK (-5) 3 ctlA = true := by decide +kernel
example : entOK (-5) 2 ctlA = false := by decide +kernel
example : entOK (-4) 3 ctlA = false := by decide +kernel
example : bndOK 4 ctlA = false := by decide +kernel

/-- The window after direction 0 with 5 left, `d₁ = 0`, entries in `[0, 5]`: digits `≤ 10`. -/
example : rangeBits 5 6 0 0 5 5 0 (constF 6 25 10) = true := by decide +kernel
example : rangeBits 5 6 0 0 5 5 0 (constF 6 25 11) = false := by decide +kernel
example : rangeBits 5 6 0 0 5 5 0 (constF 6 25 10 + 1) = false := by decide +kernel

end SignedDifferenceSets.RuleD.Tests
