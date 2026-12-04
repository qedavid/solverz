module

public import SignedDifferenceSets.ChannelMultiplierPow

/-!
# Tests for `ChannelMultiplierPow` (Tan 2018 Thm 3.4 at channel order `p^(b+1)`)

Controls (`solver/channelmultpow_tests.py`): contractions onto `ZMod (q w)` of `O25` (`q = 3`,
as C77), `O130`, `O215` (`q = 4, 8, 16`), R80's non-product CW(52, 36) on `Z4 × Z13` (`q = 4`),
`O155` (`q = 9`) and `O60` (`q = 8`, `q = 25`), each with autocorrelation `n [g = 0] + λ c`
(checked by the generator), satisfy `TwistProfile` for every unit `T` with the Kronecker
condition, and `ShiftProfilePow` when `T ≡ 1 (mod q)`; units outside that group fail, and so does
a broken list. At `b = 0` the pinned theorem restates C77's `exists_shift_of_channel`.
-/

@[expose] public section

open ComplexConjugate

namespace SignedDifferenceSets.ChannelMultiplier.PowTests

/-- A list as a function on `ZMod m`. -/
def ofList {m : ℕ} (L : List ℤ) (x : ZMod m) : ℤ := L.getD x.val 0

/-- At `b = 0` the pinned theorem is C77's `exists_shift_of_channel`. -/
example {m p w : ℕ} [NeZero m] [Fact p.Prime] (hm : m = p * w) (hpw : Nat.Coprime p w)
    {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0) (hnw : Nat.Coprime n w)
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ) (hT : (w : ZMod m) * T = w)
    (hrel : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 → ∃ η : ℂ, IsIntegral ℤ η ∧
      Descent.chi u (fun x => F (T * x)) * conj (Descent.chi u F) = n * η) :
    ∃ g : ZMod m, (w : ZMod m) * g = 0 ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + w) = C x) ∧
      ∀ x, F (T * x) = F (x - g) + C x :=
  exists_shift_of_channel_pow_of_mul_eq (b := 0) hm (by simp) hpw hn hnw hF T hT hrel

/-- `O25` onto `ZMod 21` (`q = 3`, `w = 7`) along `[0, 1]`. -/
def fO25Q3H0 : List ℤ :=
  [2,3,3,1,3,1,1,-1,3,0,1,3,1,1,-1,0,3,1,0,1,1]

example : TwistProfile (ofList (m := 21) fO25Q3H0) 1 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 21) fO25Q3H0) 1 7 7 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H0) 2 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H0) 4 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 21) fO25Q3H0) 4 7 7 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H0) 8 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H0) 11 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H0) 16 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 21) fO25Q3H0) 16 7 7 :=
  ⟨0, by decide, by decide +kernel⟩

example : ¬ TwistProfile (ofList (m := 21) fO25Q3H0) 5 7 := by decide +kernel

example : ¬ TwistProfile (ofList (m := 21) fO25Q3H0) 10 7 := by decide +kernel

/-- `fO25Q3H0` with one entry changed. -/
def fO25Q3H0Broken : List ℤ :=
  [2,4,3,1,3,1,1,-1,3,0,1,3,1,1,-1,0,3,1,0,1,1]

example : ¬ TwistProfile (ofList (m := 21) fO25Q3H0Broken) 16 7 := by decide +kernel

/-- `O25` onto `ZMod 21` (`q = 3`, `w = 7`) along `[7, 15]`. -/
def fO25Q3H1 : List ℤ :=
  [-2,2,2,3,2,0,3,1,2,2,0,2,3,0,1,2,2,0,2,0,0]

example : TwistProfile (ofList (m := 21) fO25Q3H1) 1 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 21) fO25Q3H1) 1 7 7 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H1) 2 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H1) 4 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 21) fO25Q3H1) 4 7 7 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H1) 8 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H1) 11 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 21) fO25Q3H1) 16 7 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 21) fO25Q3H1) 16 7 7 :=
  ⟨0, by decide, by decide +kernel⟩

example : ¬ TwistProfile (ofList (m := 21) fO25Q3H1) 5 7 := by decide +kernel

example : ¬ TwistProfile (ofList (m := 21) fO25Q3H1) 10 7 := by decide +kernel

/-- `O130` onto `ZMod 20` (`q = 4`, `w = 5`) along `[0, 1]`. -/
def fO130Q4H0 : List ℤ :=
  [-2,1,1,1,3,2,1,1,3,1,0,3,3,3,1,2,3,3,1,3]

example : TwistProfile (ofList (m := 20) fO130Q4H0) 1 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 20) fO130Q4H0) 1 10 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO130Q4H0) 3 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO130Q4H0) 7 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO130Q4H0) 9 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 20) fO130Q4H0) 9 10 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : ¬ TwistProfile (ofList (m := 20) fO130Q4H0) 11 10 := by decide +kernel

example : ¬ TwistProfile (ofList (m := 20) fO130Q4H0) 13 10 := by decide +kernel

/-- `O130` onto `ZMod 20` (`q = 4`, `w = 5`) along `[5, 11]`. -/
def fO130Q4H1 : List ℤ :=
  [-1,3,1,1,1,1,3,1,3,3,-1,1,3,3,3,3,1,3,1,1]

example : TwistProfile (ofList (m := 20) fO130Q4H1) 1 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 20) fO130Q4H1) 1 10 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO130Q4H1) 3 10 :=
  ⟨0, -1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO130Q4H1) 7 10 :=
  ⟨0, -1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO130Q4H1) 9 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 20) fO130Q4H1) 9 10 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : ¬ TwistProfile (ofList (m := 20) fO130Q4H1) 11 10 := by decide +kernel

example : ¬ TwistProfile (ofList (m := 20) fO130Q4H1) 13 10 := by decide +kernel

/-- `O130` onto `ZMod 20` (`q = 4`, `w = 5`) along `[15, 1]`. -/
def fO130Q4H2 : List ℤ :=
  [-1,1,1,3,1,3,3,3,3,1,-1,3,3,1,3,1,1,1,1,3]

example : TwistProfile (ofList (m := 20) fO130Q4H2) 1 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 20) fO130Q4H2) 1 10 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO130Q4H2) 3 10 :=
  ⟨0, -1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO130Q4H2) 7 10 :=
  ⟨0, -1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO130Q4H2) 9 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 20) fO130Q4H2) 9 10 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : ¬ TwistProfile (ofList (m := 20) fO130Q4H2) 11 10 := by decide +kernel

example : ¬ TwistProfile (ofList (m := 20) fO130Q4H2) 13 10 := by decide +kernel

/-- `O215` onto `ZMod 20` (`q = 4`, `w = 5`) along `[0, 1]`. -/
def fO215Q4H0 : List ℤ :=
  [0,0,0,0,2,4,0,0,2,0,2,2,2,2,0,4,2,2,0,2]

example : TwistProfile (ofList (m := 20) fO215Q4H0) 1 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 20) fO215Q4H0) 1 10 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO215Q4H0) 3 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO215Q4H0) 7 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 20) fO215Q4H0) 9 10 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 20) fO215Q4H0) 9 10 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : ¬ TwistProfile (ofList (m := 20) fO215Q4H0) 11 10 := by decide +kernel

example : ¬ TwistProfile (ofList (m := 20) fO215Q4H0) 13 10 := by decide +kernel

/-- `O215` onto `ZMod 40` (`q = 8`, `w = 5`) along `[0, 1]`. -/
def fO215Q8H0 : List ℤ :=
  [0,0,0,0,0,2,0,0,0,0,0,0,2,0,0,2,2,2,0,0,0,0,0,0,2,2,0,0,2,0,2,2,0,2,0,2,0,0,0,2]

example : TwistProfile (ofList (m := 40) fO215Q8H0) 1 20 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 40) fO215Q8H0) 1 20 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 40) fO215Q8H0) 3 20 :=
  ⟨0, -1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 40) fO215Q8H0) 9 20 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 40) fO215Q8H0) 9 20 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 40) fO215Q8H0) 27 20 :=
  ⟨0, -1, by decide, by decide +kernel⟩

/-- `O215` onto `ZMod 80` (`q = 16`, `w = 5`) along `[0, 1]`. -/
def fO215Q16H0 : List ℤ :=
  [-2,0,0,0,0,1,0,0,0,0,0,0,1,0,0,1,1,1,0,0,-2,0,0,0,1,1,0,0,1,0,2,1,0,1,0,1,0,0,0,1,2,0,0,0,0,1,
  0,0,0,0,0,0,1,0,0,1,1,1,0,0,2,0,0,0,1,1,0,0,1,0,0,1,0,1,0,1,0,0,0,1]

example : TwistProfile (ofList (m := 80) fO215Q16H0) 1 40 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 80) fO215Q16H0) 1 40 5 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 80) fO215Q16H0) 3 40 :=
  ⟨20, -1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 80) fO215Q16H0) 9 40 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 80) fO215Q16H0) 27 40 :=
  ⟨20, -1, by decide, by decide +kernel⟩

/-- `CW52` onto `ZMod 52` (`q = 4`, `w = 13`) along `[13, 4]`. -/
def fCW52Q4H0 : List ℤ :=
  [-1,1,-1,1,-1,1,0,0,-1,1,0,0,-1,0,1,1,0,-1,0,1,1,0,-1,-1,-1,-1,1,1,1,1,1,1,0,0,1,1,0,0,1,0,-1,1,
  0,-1,0,1,-1,0,1,-1,1,-1]

example : TwistProfile (ofList (m := 52) fCW52Q4H0) 1 26 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 52) fCW52Q4H0) 1 26 13 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 52) fCW52Q4H0) 3 26 :=
  ⟨22, -1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 52) fCW52Q4H0) 9 26 :=
  ⟨12, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 52) fCW52Q4H0) 9 26 13 :=
  ⟨12, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 52) fCW52Q4H0) 27 26 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 52) fCW52Q4H0) 29 26 :=
  ⟨22, -1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 52) fCW52Q4H0) 29 26 13 :=
  ⟨48, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 52) fCW52Q4H0) 35 26 :=
  ⟨12, 1, by decide, by decide +kernel⟩

example : ¬ TwistProfile (ofList (m := 52) fCW52Q4H0) 5 26 := by decide +kernel

example : ¬ TwistProfile (ofList (m := 52) fCW52Q4H0) 7 26 := by decide +kernel

/-- `O155` onto `ZMod 63` (`q = 9`, `w = 7`) along `[1]`. -/
def fO155Q9H0 : List ℤ :=
  [2,0,0,0,0,0,0,2,0,2,0,0,0,2,2,2,0,0,2,2,0,0,0,2,0,0,2,2,2,2,2,0,0,0,0,2,2,0,2,2,0,2,0,2,0,2,2,
  0,0,2,0,2,2,2,2,0,2,2,2,0,2,0,0]

example : TwistProfile (ofList (m := 63) fO155Q9H0) 1 21 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 63) fO155Q9H0) 1 21 7 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 63) fO155Q9H0) 2 21 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 63) fO155Q9H0) 4 21 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 63) fO155Q9H0) 8 21 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 63) fO155Q9H0) 16 21 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 63) fO155Q9H0) 32 21 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ¬ TwistProfile (ofList (m := 63) fO155Q9H0) 5 21 := by decide +kernel

example : ¬ TwistProfile (ofList (m := 63) fO155Q9H0) 10 21 := by decide +kernel

/-- `O60` onto `ZMod 200` (`q = 8`, `w = 25`) along `[1]`. -/
def fO60Q8H0 : List ℤ :=
  [-1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,1,1,1,0,0,1,1,1,1,0,0,1,1,1,0,1,1,0,1,1,1,0,1,1,1,1,
  0,1,1,-1,1,0,1,1,0,0,1,0,1,0,0,0,1,1,1,1,0,1,1,0,1,1,1,1,1,1,0,1,1,1,1,0,0,0,1,0,1,1,1,1,1,1,0,
  1,0,0,1,1,1,-1,0,1,0,0,1,1,1,1,1,1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,
  1,1,1,0,1,1,1,0,0,-1,1,1,1,1,1,1,0,1,0,1,1,1,0,1,1,1,1,1,1,1,0,1,0,1,1,0,1,0,0,1,1,1,1,1,1,1,0,
  1,0,1,0,1,1,1,1,1,1,1,1]

example : TwistProfile (ofList (m := 200) fO60Q8H0) 1 100 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 200) fO60Q8H0) 1 100 25 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 200) fO60Q8H0) 7 100 :=
  ⟨50, -1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 200) fO60Q8H0) 49 100 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 200) fO60Q8H0) 49 100 25 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 200) fO60Q8H0) 143 100 :=
  ⟨50, -1, by decide, by decide +kernel⟩

/-- `O60` onto `ZMod 200` (`q = 25`, `w = 8`) along `[1]`. -/
def fO60Q25H0 : List ℤ :=
  [-1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,0,1,1,1,1,1,0,0,1,1,1,1,0,0,1,1,1,0,1,1,0,1,1,1,0,1,1,1,1,
  0,1,1,-1,1,0,1,1,0,0,1,0,1,0,0,0,1,1,1,1,0,1,1,0,1,1,1,1,1,1,0,1,1,1,1,0,0,0,1,0,1,1,1,1,1,1,0,
  1,0,0,1,1,1,-1,0,1,0,0,1,1,1,1,1,1,1,1,1,1,0,0,1,1,0,1,1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,
  1,1,1,0,1,1,1,0,0,-1,1,1,1,1,1,1,0,1,0,1,1,1,0,1,1,1,1,1,1,1,0,1,0,1,1,0,1,0,0,1,1,1,1,1,1,1,0,
  1,0,1,0,1,1,1,1,1,1,1,1]

example : TwistProfile (ofList (m := 200) fO60Q25H0) 1 40 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : ShiftProfilePow (ofList (m := 200) fO60Q25H0) 1 40 8 :=
  ⟨0, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 200) fO60Q25H0) 7 40 :=
  ⟨150, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 200) fO60Q25H0) 49 40 :=
  ⟨0, 1, by decide, by decide +kernel⟩

example : TwistProfile (ofList (m := 200) fO60Q25H0) 143 40 :=
  ⟨150, 1, by decide, by decide +kernel⟩

end SignedDifferenceSets.ChannelMultiplier.PowTests
