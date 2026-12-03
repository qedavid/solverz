module

public import SignedDifferenceSets.IndexQSign
public import SignedDifferenceSets.IndexQSplit
public import SignedDifferenceSets.SetCheck

/-!
# Tests for F4's index-q reduction (`IndexQ.lean`, `IndexQSign.lean`, `IndexQSplit.lean`)

Controls: the Singer (91, 10, 1) difference set in `ZMod 91` (`n = 9`, fixed by the C9 multiplier
`3`) meets the forced-zero bound for every shift; `ForcedRow` refuses its row for a shift, and
every `exists` row in the table (`solver/indexqrows.py` scan: 0 of them pass). The split search
finds planted vectors `±δ_z` (`n = 1`) and `±2 δ_z` (`n = 4`), so `splitCheck` fails on them.
Broken certificates (a shift with too many free points, a non-multiplier, a wrong sign sum) are
refused. The signed bound holds on the Singer set (`s = 10 = k`, no minus point).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

open IndexQ IndexQSplit

/-- The Singer (91, 10, 1) difference set `{0, 1, 3, 9, 27, 49, 56, 61, 77, 81}` in `ZMod 91`. -/
def singerQ : ZMod 91 → SignType :=
  fun x => ofMasks (2 ^ 0 + 2 ^ 1 + 2 ^ 3 + 2 ^ 9 + 2 ^ 27 + 2 ^ 49 + 2 ^ 56 + 2 ^ 61 + 2 ^ 77 +
    2 ^ 81) 0 (Indexed.equiv x)

theorem singerQ_isSDS : IsSDS 10 1 singerQ :=
  isSDS_of_checkSet (G := ZMod 91) (by decide +kernel)

theorem singerQ_fixed : ∀ t ∈ [3, 9, 27, 81, 61], ∀ x : ZMod 91, singerQ (t • x) = singerQ x := by
  decide +kernel

/-- The forced-zero bound holds on the control, at the shift `13`. -/
example : 2 * ((10 : ℤ) - 1) ≤ 4 * ((Finset.univ.filter fun x : ZMod 91 =>
    ∀ t ∈ [3, 9, 27, 81, 61], t • x ≠ x + 13).card : ℤ) :=
  two_mul_le_forced singerQ_isSDS (by decide) _ singerQ_fixed

-- The Singer row is refused at that shift (the set exists).
example : ¬ ForcedRow [91] 10 1 [3, 9, 27, 81, 61] 13 := by decide +kernel

-- N6011's certificate passes; a shift with too many free points, and the non-multiplier `3`,
-- are refused.
example : ForcedRow [2, 80] 123 2 [11, 41, 51] 40 := by decide +kernel
example : ¬ ForcedRow [2, 80] 123 2 [11, 41, 51] 1 := by decide +kernel
example : ¬ ForcedRow [2, 80] 123 2 [3] 40 := by decide +kernel

-- The signed bound on the control, and its row refused; a wrong sign sum for N63314 refused.
example : 2 * ((10 : ℤ) - 1) ≤ ((Finset.univ.filter fun x : ZMod 91 =>
    ∀ t ∈ [3, 9, 27, 81, 61], t • x ≠ x + 13).card : ℤ) + 3 * ((10 : ℤ) - ∑ x, (singerQ x : ℤ)) :=
  two_mul_le_forced_minus singerQ_isSDS (by decide) _ singerQ_fixed
example : ¬ ForcedSignRow [91] 10 1 [3, 9, 27, 81, 61] 13 10 := by decide +kernel
example : ¬ ForcedSignRow [475] 238 117 [11] 95 230 := by decide +kernel

-- The split search finds planted vectors (`n = 1`: `±δ_z`; `n = 4`: `±2 δ_z`), so it fails.
example : splitCheck (Indexed.size (ZMod 7)) (Indexed.size (ZMod 5)) (Indexed.addIdx (ZMod 7))
    (Indexed.addIdx (ZMod 7 × ZMod 5)) 11 1 2 = false := by decide +kernel

example : splitCheck (Indexed.size (ZMod 7)) (Indexed.size (ZMod 5)) (Indexed.addIdx (ZMod 7))
    (Indexed.addIdx (ZMod 7 × ZMod 5)) 11 4 2 = false := by decide +kernel

end SignedDifferenceSets.Tests
