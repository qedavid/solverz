module

public import SignedDifferenceSets.RuleTQuot

/-!
# Tests for rule T on a quotient (`RuleTQuot.lean`)

Controls (R84 Finding 6): `exists` rows whose quotient `ZMod p × ZMod r` has fibre `c ≠ p` keep
channels in the box `B = ⌊2c/q⌋`, so the search fails there: N4161 (`(3; Z_5)`, fibre 9, `q = 3`),
N19854 (`(3; Z_7)`, fibre 13, `q = 3`, `B = 8`), N1927 (`(3; Z_11)`, fibre 3, `q = 1`). Broken
inputs are refused: a box one too small (`B = 0` for N16674), a `t` outside Tan's group
(`t = 52` for N4581: `5` is not a square mod 47), wrong orbit labels.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.RuleTQuot

open SignedDifferenceSets.RuleT

/-- The table of `cntL` for `g < r`, `j, j' < J`. -/
def tabOf (r : ℕ) (lab : List ℕ) (J : ℕ) : List (List (List ℕ)) :=
  (List.range r).map fun g => (List.range J).map fun j => (List.range J).map fun j' =>
    cntL r lab g j j'

/-- N4161 (exists): fibre 9 on `ZMod 3 × ZMod 5`, `t = 7`, channels found. -/
example : LabOK 5 7 [0, 1] [0, 1, 1, 1, 1] := by decide +kernel

example : ruleTSearch 3 5 9 6 [0, 1] [0, 1, 1, 1, 1] (tabOf 5 [0, 1, 1, 1, 1] 2) 1 0 = false := by
  decide +kernel

/-- N19854 (exists): fibre 13 on `ZMod 3 × ZMod 7`, `B = ⌊26/3⌋ = 8`, channels found. -/
example : ruleTSearch 3 7 9 8 [0, 1] [0, 1, 1, 1, 1, 1, 1] (tabOf 7 [0, 1, 1, 1, 1, 1, 1] 2) 1 0 =
    false := by
  decide +kernel

/-- N1927 (exists): fibre 3 on `ZMod 3 × ZMod 11`, `q = 1`, `t = 25`, channels found. -/
example : LabOK 11 25 [0, 1, 2] [0, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2] := by decide +kernel

example : ruleTSearch 3 11 27 6 [0, 1, 2] [0, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2]
    (tabOf 11 [0, 1, 2, 1, 1, 1, 2, 2, 2, 1, 2] 3) 1 0 = false := by
  decide +kernel

/-- A box one too small fails the hypothesis `2c < q (B + 1)` (N16674: `c = 3`, `q = 5`). -/
example : ¬ (2 * 3 < 5 * (0 + 1)) := by decide

/-- A multiplier outside Tan's group fails `TanOK` (N4581, `t ≡ 5 mod 47`). -/
example : ¬ TanOK (3 * 47) 52 63 := by decide +kernel

/-- Wrong labels fail `LabOK`. -/
example : ¬ LabOK 11 25 [0, 1, 2] [0, 1, 1, 2, 1, 1, 2, 2, 2, 1, 2] := by decide +kernel

end SignedDifferenceSets.Tests.RuleTQuot
