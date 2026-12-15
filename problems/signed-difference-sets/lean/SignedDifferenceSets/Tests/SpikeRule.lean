module

public import SignedDifferenceSets.SpikeRuleRow

/-!
# Tests for the spike rule (R94)

- `spikeOK` holds on a row's numbers and fails where odd fibres exist: the `λ = 0` odd-fibre
  CW(42, 16) (`P = Z₃`, `R = 4`, `s = ±4`, `|Q| = 7`) and the doubled `(42, 18, 2)` set O61
  (`n = 16`, `s = 10`, `P = Z₃`, `|Q| = 7`).
- `SpikeNum` refuses broken inputs: `t ≡ 1 (mod p)`, a wrong `M`, `R² ≠ n`, `|P|` not prime.
- The even branch's search finds the circulant weighing matrix CW(7, 4) (`T T* = 4`, fixed by
  `2`): `halfCheck` is `false` there, so a `none` from it has content.
-/

namespace SignedDifferenceSets.SpikeRule.Tests

/-- N13517's numbers: the rule fires. -/
example : spikeOK 13 10 62 9 = true := by decide

/-- CW(42, 16), an odd-fibre pair at `λ = 0`: the rule does not fire. -/
example : spikeOK 3 4 4 7 = false := by decide

/-- O61, SDS (42, 18, 2) with only even fibres: the rule does not fire on `P = Z₃`. -/
example : spikeOK 3 4 10 7 = false := by decide

/-- N13517's arithmetic passes. -/
example : SpikeNum [117] [13] [9] 116 16 8 10 9 13 27 := by decide +kernel

/-- `t = 14 ≡ 1 (mod 13)`: refused. -/
example : ¬ SpikeNum [117] [13] [9] 116 16 14 10 9 13 27 := by decide +kernel

/-- `M = 28 ≢ 0 (mod 9)`: refused. -/
example : ¬ SpikeNum [117] [13] [9] 116 16 8 10 9 13 28 := by decide +kernel

/-- `R = 8`, `R² ≠ n = 100`: refused. -/
example : ¬ SpikeNum [117] [13] [9] 116 16 8 8 9 13 27 := by decide +kernel

/-- `P = Z₉` is not of prime order: refused. -/
example : ¬ SpikeNum [117] [9] [13] 116 16 8 10 13 9 27 := by decide +kernel

/-- CW(7, 4) exists: the even branch's search does not rule it out. -/
example : onGrp [7] (fun v add => Halving.halfCheck v add 1 4 0 4 2 2) = false := by
  decide +kernel

end SignedDifferenceSets.SpikeRule.Tests
