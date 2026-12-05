module

public import SignedDifferenceSets.OneZeroRational
public import SignedDifferenceSets.SetCheck

/-!
# Tests for the one-zero rule (`OneZero.lean`)

Control: the Berlekamp–van Lint–Seidel SDS (243, 242, 161) on `(ZMod 3)⁵` (N15234, `exists`): one
zero, minus set the (243, 22, 1, 2) PDS of the ternary Golay code, checked by `checkSet`. It meets
the rule's hypotheses (`n = 81 ≡ 1 mod 4`) with `s = 198 = 9 · 22`, so the rule holds and
`OneZeroRow` refuses the row. So do the `exists` rows (5, 4, −1) and (9, 8, −1) (`s = 0`). Broken
inputs (a wrong `s`, `n ≢ 1 mod 4`) are refused; N1333's certificate passes. Rationality
(`OneZeroRational`): the control is symmetric, `n = 9²`, so `x ↦ 11 x` fixes it, as the kernel
confirms directly.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

open OneZero

/-- The plus points of the BvLS set, as bits over `Indexed`'s numbers of `(ZMod 3)⁵`. -/
def bvlsPlus : ℕ :=
  13913866715223585980677153677418426056572155865446729838393827451189853104

/-- The minus points of the BvLS set (22: the Golay code's columns and their negatives). -/
def bvlsMinus : ℕ :=
  220909803003488655989226328524922070047715309558221826579022159151105102

/-- The BvLS SDS (243, 242, 161), zero at `0`. -/
def bvls : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 → SignType :=
  fun x => ofMasks bvlsPlus bvlsMinus (Indexed.equiv x)

theorem bvls_isSDS : IsSDS 242 161 bvls :=
  isSDS_of_checkSet (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) (by decide +kernel)

theorem card_z3_5 : Fintype.card (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) = 243 := by
  simp

/-- The rule on the control: its sign sum is `0` or a multiple of `9`. -/
theorem bvls_rule : ∑ x, (bvls x : ℤ) = 0 ∨ ∃ m : ℤ, m * m = 81 ∧ m ∣ ∑ x, (bvls x : ℤ) := by
  have h := IsSDS.sum_eq_zero_or (D := bvls) (lam := 161) (by rw [card_z3_5]; exact bvls_isSDS)
    (by rw [card_z3_5]; norm_num) (by rw [card_z3_5]; norm_num)
  rw [card_z3_5] at h
  norm_num at h
  exact h

theorem bvls_symm : ∀ x, bvls (-x) = bvls x := by decide +kernel

/-- Rationality on the control: `n = 81 = 9²`, `p = 11 ∤ 3 · 243`. -/
theorem bvls_fixed (x : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : bvls (11 • x) = bvls x :=
  bvls_isSDS.nsmul_eq_of_sq bvls_symm (m := 9) (by norm_num) (by norm_num) (by norm_num)
    (by rw [card_z3_5]; norm_num) (by norm_num) x

-- The same, checked directly.
example : ∀ x, bvls (11 • x) = bvls x := by decide +kernel

-- N15234 (243, 242, 161) exists: `s = 198`, `9 ∣ 198`, the row is refused.
example : ¬ OneZeroRow 243 161 198 := by decide +kernel

-- N1 (5, 4, −1) and N2 (9, 8, −1) exist: `s = 0`.
example : ¬ OneZeroRow 5 (-1) 0 := by decide +kernel
example : ¬ OneZeroRow 9 (-1) 0 := by decide +kernel

-- Broken inputs: a wrong `s` for N1333, and `n = 62 ≢ 1 (mod 4)`.
example : ¬ OneZeroRow 81 19 41 := by decide +kernel
example : ¬ OneZeroRow 81 18 40 := by decide +kernel

-- N1333's certificate passes.
example : OneZeroRow 81 19 40 := by decide +kernel

end SignedDifferenceSets.Tests
