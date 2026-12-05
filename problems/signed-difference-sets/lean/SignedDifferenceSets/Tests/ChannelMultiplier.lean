module

public import SignedDifferenceSets.ChannelMultiplier

/-!
# Tests for `ChannelMultiplier` (Tan 2018 Thm 3.4, channel form)

Controls: the line contractions of `O25`, `O23`, `O235` onto `ZMod (p r)`
(`solver/channelmult_tests.py`) have the autocorrelation `n [g = 0] + λ p` and the
`ShiftProfile` for `T` in Tan's group (`T = 4`, `4`, `16`); a unit outside it (`10`, `7`, `31`)
fails on some line, and a broken contraction fails. At `p = 2` the conclusion is the
twisted-contraction invariance of C53 (`Channel.lean`).
-/

@[expose] public section

namespace SignedDifferenceSets.ChannelMultiplier.Tests

/-- A list as a function on `ZMod m`. -/
def ofList {m : ℕ} (L : List ℤ) (x : ZMod m) : ℤ := L.getD x.val 0

/-- `O25`, line 0: its contraction onto `ZMod 21`. -/
def fO25L0 : List ℤ := [-2,2,2,3,2,0,3,1,2,2,0,2,3,0,1,2,2,0,2,0,0]
/-- `O25`, line 1: its contraction onto `ZMod 21`. -/
def fO25L1 : List ℤ := [-2,2,2,3,2,0,3,1,2,2,0,2,3,0,1,2,2,0,2,0,0]
/-- `O25`, line 2: its contraction onto `ZMod 21`. -/
def fO25L2 : List ℤ := [2,2,2,-1,2,2,-1,-1,2,2,2,2,-1,2,-1,2,2,2,2,2,2]
/-- `O25`, line 3: its contraction onto `ZMod 21`. -/
def fO25L3 : List ℤ := [2,3,3,1,3,1,1,-1,3,0,1,3,1,1,-1,0,3,1,0,1,1]
/-- `O23`, line 0: its contraction onto `ZMod 15`. -/
def fO23L0 : List ℤ := [3,1,1,1,1,-3,1,1,1,1,-3,1,1,1,1]
/-- `O23`, line 1: its contraction onto `ZMod 15`. -/
def fO23L1 : List ℤ := [-1,-1,-1,2,-1,-1,2,2,-1,2,-1,2,2,2,2]
/-- `O23`, line 2: its contraction onto `ZMod 15`. -/
def fO23L2 : List ℤ := [-1,0,0,0,0,-1,0,3,0,0,-1,3,0,3,3]
/-- `O23`, line 3: its contraction onto `ZMod 15`. -/
def fO23L3 : List ℤ := [-1,3,3,0,3,-1,0,0,3,0,-1,0,0,0,0]
/-- `O235`, line 0: its contraction onto `ZMod 35`. -/
def fO235L0 : List ℤ := [-1,0,0,1,0,1,1,4,0,0,1,0,1,1,4,5,0,1,0,1,1,4,0,0,1,5,1,1,4,0,5,1,0,1,1]
/-- `O235`, line 1: its contraction onto `ZMod 35`. -/
def fO235L1 : List ℤ := [3,2,2,0,1,1,2,3,2,2,5,1,1,2,3,-3,2,0,1,1,-3,3,2,2,0,1,1,2,3,2,-3,0,1,1,2]
/-- `O235`, line 2: its contraction onto `ZMod 35`. -/
def fO235L2 : List ℤ := [3,2,2,0,1,1,2,3,2,2,5,1,1,2,3,-3,2,0,1,1,-3,3,2,2,0,1,1,2,3,2,-3,0,1,1,2]
/-- `O235`, line 3: its contraction onto `ZMod 35`. -/
def fO235L3 : List ℤ := [3,0,0,2,1,1,0,3,0,0,-3,1,1,0,3,5,0,2,1,1,5,3,0,0,2,1,1,0,3,0,5,2,1,1,0]
/-- `O235`, line 4: its contraction onto `ZMod 35`. -/
def fO235L4 : List ℤ := [3,0,0,2,1,1,0,3,0,0,-3,1,1,0,3,5,0,2,1,1,5,3,0,0,2,1,1,0,3,0,5,2,1,1,0]
/-- `O235`, line 5: its contraction onto `ZMod 35`. -/
def fO235L5 : List ℤ := [-1,1,1,0,1,5,0,4,1,1,5,1,0,0,4,1,1,0,1,0,5,4,1,1,0,1,0,0,4,1,1,0,1,0,0]

example : ShiftProfile (ofList (m := 21) fO25L0) 4 7 3 := by decide +kernel

example : ShiftProfile (ofList (m := 21) fO25L1) 4 7 3 := by decide +kernel

example : ShiftProfile (ofList (m := 21) fO25L2) 4 7 3 := by decide +kernel

example : ShiftProfile (ofList (m := 21) fO25L3) 4 7 3 := by decide +kernel

example : ¬ ShiftProfile (ofList (m := 21) fO25L1) 10 7 3 := by decide +kernel

example : ShiftProfile (ofList (m := 15) fO23L0) 4 5 3 := by decide +kernel

example : ShiftProfile (ofList (m := 15) fO23L1) 4 5 3 := by decide +kernel

example : ShiftProfile (ofList (m := 15) fO23L2) 4 5 3 := by decide +kernel

example : ShiftProfile (ofList (m := 15) fO23L3) 4 5 3 := by decide +kernel

example : ¬ ShiftProfile (ofList (m := 15) fO23L1) 7 5 3 := by decide +kernel

example : ShiftProfile (ofList (m := 35) fO235L0) 16 7 5 := by decide +kernel

example : ShiftProfile (ofList (m := 35) fO235L1) 16 7 5 := by decide +kernel

example : ShiftProfile (ofList (m := 35) fO235L2) 16 7 5 := by decide +kernel

example : ShiftProfile (ofList (m := 35) fO235L3) 16 7 5 := by decide +kernel

example : ShiftProfile (ofList (m := 35) fO235L4) 16 7 5 := by decide +kernel

example : ShiftProfile (ofList (m := 35) fO235L5) 16 7 5 := by decide +kernel

example : ¬ ShiftProfile (ofList (m := 35) fO235L1) 31 7 5 := by decide +kernel

/-- `O25`'s line 0 is a genuine contraction: autocorrelation `36 [g = 0] + 33`. -/
example : ∀ g : ZMod 21, ∑ h : ZMod 21, ofList fO25L0 h * ofList fO25L0 (h + g) =
    (if g = 0 then 36 else 0) + 33 := by decide +kernel

/-- `T = 4` meets the hypothesis of `exists_shift_of_prime` at `n = 36` on `ZMod 21`:
`4 ≡ 2^2 (mod 21)` and `4 ≡ 3^4 (mod 7)`. -/
example : (4 : ZMod 21).val ≡ 2 ^ 2 [MOD 21 / 2 ^ 0] ∧
    (4 : ZMod 21).val ≡ 3 ^ 4 [MOD 21 / 3 ^ 1] := by
  decide

/-- A broken contraction (one entry of `O25`'s line 0 changed) fails. -/
example : ¬ ShiftProfile (ofList (m := 21) (fO25L0.set 3 2)) 4 7 3 := by decide +kernel

/-- `p = 2` (C53's case): the twisted contraction `F x − F (x + r)` is invariant up to the shift. -/
example {m r : ℕ} {F C : ZMod m → ℤ} {T g : ZMod m} (hT : (r : ZMod m) * T = r)
    (hC : ∀ x, C (x + r) = C x) (h : ∀ x, F (T * x) = F (x - g) + C x) (x : ZMod m) :
    F (T * x + r) - F (T * x) = F (x - g + r) - F (x - g) := by
  simpa using sub_eq_of_shift hT hC h x 1

end SignedDifferenceSets.ChannelMultiplier.Tests
