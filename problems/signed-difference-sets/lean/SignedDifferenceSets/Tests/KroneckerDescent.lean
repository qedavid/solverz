module

public import SignedDifferenceSets.KroneckerDescent

/-!
# Tests of Kronecker descent on a prime quotient (`KroneckerDescent`, `RCosetRows`)

A kill as the rows state it; controls on rows with a known SDS whose quotient's prime divides `n`
(the row hypotheses hold there, so the theorem's hypotheses are met by real sets, and the search
finds their vectors); broken certificates the row hypotheses refuse.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.KroneckerDescent

/-- N6075, (161, 49, 3) in C₁₆₁, `n = 46 = 2 · 23`: on C₂₃ (`c = 7`, ramified) descent fixes a
translate by `x ↦ 2x` (order 11), three classes, and no value on them meets C3. -/
example : ¬ HasSDS (ZMod 161) 49 3 :=
  not_hasSDS_of_rcosetRow (ms := [161]) (A := [1]) (P := [1]) (M := 23) (c := 7) (t := 2)
    (r := 11) (s := 23) (by decide +kernel) (by decide +kernel) _

-- Control: N8 exists ((13, 12, −1) in C₁₃, `n = 13 = M`, Paley): the row hypotheses hold with
-- `x ↦ 3x` (order 3), and the search finds its vector.
example : RCosetRow [13] [1] [1] 13 1 12 (-1) 3 3 0 := by decide +kernel

example : cosetSearch [13] 1 12 (-1) 3 0 = false := by decide +kernel

-- Control: N360 exists ((49, 48, −1) in C₇ × C₇, `n = 49`): on the first factor's C₇ (`c = 7`)
-- with `x ↦ 2x` (order 3).
example : RCosetRow [7, 7] [1, 0] [1, 0] 7 7 48 (-1) 2 3 0 := by decide +kernel

example : cosetSearch [7] 7 48 (-1) 2 0 = false := by decide +kernel

-- Broken certificates for N6075: `x ↦ 5x` (`5^11 ≢ 1`), `x ↦ x`, `x ↦ 22x` (order 2, even),
-- `s = 22` misses C1, `c = 6` misses `v = c M`, `M = 161` is not prime.
example : ¬ RCosetRow [161] [1] [1] 23 7 49 3 5 11 23 := by decide +kernel

example : ¬ RCosetRow [161] [1] [1] 23 7 49 3 1 1 23 := by decide +kernel

example : ¬ RCosetRow [161] [1] [1] 23 7 49 3 22 2 23 := by decide +kernel

example : ¬ RCosetRow [161] [1] [1] 23 7 49 3 2 11 22 := by decide +kernel

example : ¬ RCosetRow [161] [1] [1] 23 6 49 3 2 11 23 := by decide +kernel

example : ¬ RCosetRow [161] [1] [1] 161 1 49 3 2 11 23 := by decide +kernel

-- The decomposition condition alone: on C₃₁ with `n = 2`, `x ↦ 8x` (in `⟨2⟩`, order 5) passes
-- and `x ↦ 5x` (order 3, not a power of 2 mod 31) is refused.
example : RCosetRow [31] [1] [1] 31 1 4 2 8 5 8 := by decide +kernel

example : ¬ RCosetRow [31] [1] [1] 31 1 4 2 5 3 8 := by decide +kernel

end SignedDifferenceSets.Tests.KroneckerDescent
