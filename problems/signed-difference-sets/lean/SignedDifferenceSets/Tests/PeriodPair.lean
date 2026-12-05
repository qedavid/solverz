module

public import SignedDifferenceSets.PeriodPairRows

/-!
# Tests for the quadratic period pair (R92)

Control: the quadratic residues of Z₇ (7, 3, 1) on `ZMod 1 × ZMod 7` (`F` trivial) satisfy the
pair identity `z z* + 7 v v* = 4n` (`z = −1`, `v = 1`, `n = 2`). `(r, p) = (11, 31)` on Z₃²,
where R92 found pairs in the box, is refused by both rules; so are broken bounds and a wrong
class count.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.PeriodPairTest

open SignedDifferenceSets.PeriodPair SignedDifferenceSets.PeriodPairRows

/-- The quadratic residues `{1, 2, 4}` of Z₇. -/
def qr7 (x : ZMod 1 × ZMod 7) : SignType := if x.2 ∈ [1, 2, 4] then 1 else 0

theorem qr7_isSDS : IsSDS 3 1 qr7 := by
  unfold IsSDS qr7
  decide

theorem qr7_rep : ∀ f a, qr7 (f, a) = qr7 (f, rep7 (cls7 a)) := by
  decide

/-- Q1 on a real set: `z z* + 7 v v* = 4 · 2` at `0`. -/
example : corr (pz qr7 rep7) (pz qr7 rep7) 0 + ((7 : ℕ) : ℤ) * corr (pv qr7 rep7) (pv qr7 rep7) 0
    = 8 := by
  have h := (pair_corr qr7_isSDS cls7 rep7 qr7_rep (b₁ := 1) (b₂ := 3) (by decide) (by decide)
    hM7 hM7' 0).1
  simpa using h

/-- `(11, 31)` on Z₃² (in-box pairs exist): Q3b needs `X ≤ 25`, Q3a fails at `N(v) = 9`. -/
example : ¬ PairKills 31 11 9 4 145 := by decide +kernel

example : checkB 31 11 25 = true := by decide +kernel

/-- N23729: `X` above the least admissible norm `625` is refused. -/
example : ¬ PairKills 181 11 27 0 626 := by decide +kernel

/-- N23729: `X` not above `16 |F| = 432` is refused. -/
example : ¬ PairKills 181 11 27 0 432 := by decide +kernel

/-- N8568 (`n = 151`): Q3a is refused (`N(v) = 4` has units `2u`). -/
example : checkA 151 7 4 = false := by decide +kernel

/-- A wrong second class (`b₂ = 2`, a square) breaks the count identity. -/
example : ¬ ∀ i j, 4 * clsCount cls7 0 i j - 2 * clsCount cls7 1 i j -
    2 * clsCount cls7 2 i j = zc i * zc j + ((7 : ℕ) : ℤ) * (vc i * vc j) := by
  decide +kernel

/-- N626 in its concrete form. -/
example : ¬ HasSDS (ZMod 3 × ZMod 21) 38 1 := n626_not_hasSDS

end SignedDifferenceSets.Tests.PeriodPairTest
