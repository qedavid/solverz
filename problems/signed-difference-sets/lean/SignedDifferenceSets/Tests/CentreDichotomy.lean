module

public import SignedDifferenceSets.CentreDichotomy

/-!
# Tests for the centre dichotomy (`CentreDichotomy.lean`)

Controls (R84 Finding 2, the engine run on `exists` rows): N638 `(63, 47, 11)` on `ZMod 3 × ZMod 21`
(stored set O25) has a contraction to `ZMod 3 × ZMod 7` fixed by `t = 4` (case I search fails) and
one to `ZMod 7` fixed by `t₂ = 2` and constant mod 3 (case II search fails for residue 0); `s = 27`.
Broken inputs are refused: a `t₂` outside C10's group (`MultOK` fails), case II claimed impossible
when `p² ∣ n` (N37263, `n = 324`), and a wrong `hT` (`t ≢ 1 mod p`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.CentreDichotomy

open SignedDifferenceSets.CosetSearch SignedDifferenceSets.CentreDichotomy

/-- N638 case I: a fixed contraction exists. -/
example : cosetCheck (Indexed.size (ZMod 3 × ZMod 7)) (Indexed.addIdx (ZMod 3 × ZMod 7)) 3 47 11 4
    27 = false := by
  decide +kernel

/-- N638 case II: a fixed contraction to `ZMod 7` constant mod 3 exists. -/
example : cosetCheckR (Indexed.size (ZMod 7)) (Indexed.addIdx (ZMod 7)) 9 47 11 2 27 3 0 =
    false := by
  decide +kernel

/-- The multipliers of the rows pass, a non-multiplier fails. -/
example : MultOK 13 3 12 ∧ MultOK 23 2 324 := by decide +kernel

example : ¬ MultOK 13 2 12 := by decide +kernel

/-- `p² ∣ n` for N37263: case II cannot be skipped. -/
example : ¬ (324 % 2 ^ 2 ≠ 0) := by decide

/-- `t = 17 ≢ 1 (mod 3)` fails `r t = r` on `ZMod 39`. -/
example : ¬ ((13 : ZMod (3 * 13)) * 17 = 13) := by decide

end SignedDifferenceSets.Tests.CentreDichotomy
