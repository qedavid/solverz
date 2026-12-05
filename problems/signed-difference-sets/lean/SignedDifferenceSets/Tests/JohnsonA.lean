module

public import SignedDifferenceSets.JohnsonA

/-!
# Tests for Theorem A (Remark johnsonA)

`β` on the four E35 cases (N31416: 3, N9542: 48, N33768/N33766: 6) and on the `(7, 3, 1)`
difference set (`1`, Hall's `λ`). Theorem A applied to the Fano set `{1, 2, 4}` in `ZMod 7`:
`t = 2` (`2` is `2`-good, `M_2 = 2 > β = 1`) is a multiplier fixing a translate, as it is.
The row form refuses an existing set: the orbit exhaust of the Fano set fails.
-/

@[expose] public section

namespace SignedDifferenceSets.JohnsonA

-- `β = λ + min(k, v − |s|) − |s|` on the four cases, and on the Fano set
example : beta 341 21 1 19 = 3 := by decide +kernel
example : beta 198 150 50 100 = 48 := by decide +kernel
example : beta 352 40 4 38 = 6 := by decide +kernel
example : beta 352 40 4 (-38) = 6 := by decide +kernel
example : beta 7 3 1 3 = 1 := by decide +kernel

/-- The `(7, 3, 1)` difference set `{1, 2, 4}`. -/
def fano : ZMod 7 → SignType := fun x => if x = 1 ∨ x = 2 ∨ x = 4 then 1 else 0

theorem fano_isSDS : IsSDS 3 1 fano := by
  unfold IsSDS fano
  decide +kernel

theorem ordCompl_two_seven : ordCompl[2] 7 = 7 := by
  rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 7), pow_zero, Nat.div_one]

-- `2` is `2`-good for `exp = 7`
theorem isGood_fano : IsGood (AddMonoid.exponent (ZMod 7)) 2 2 := by
  unfold IsGood
  rw [ZMod.exponent, ordCompl_two_seven]
  exact ⟨1, Or.inl (by decide +kernel)⟩

-- Theorem A on the Fano set: `t = 2` fixes a translate
example : ∃ c : ZMod 7, ∀ x, fano (2 • x + c) = fano (x + c) := by
  have hs : ∑ x, (fano x : ℤ) = 3 := by unfold fano; decide +kernel
  have hM : (2 : ℕ) ∣ johnsonM 7 (AddMonoid.exponent (ZMod 7))
      (((3 : ℕ) : ℤ) - 1).toNat ((2 : ℕ) : ℤ) := by
    have h := pow_dvd_johnsonM (v := 7) (e := AddMonoid.exponent (ZMod 7))
      (n := (((3 : ℕ) : ℤ) - 1).toNat) (t := ((2 : ℕ) : ℤ)) Nat.prime_two (by decide)
      (by decide) isGood_fano
    rwa [show (((3 : ℕ) : ℤ) - 1).toNat = 2 by decide,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 7),
      Nat.Prime.factorization_self Nat.prime_two, pow_one] at h
  obtain ⟨-, c, hc⟩ := IsSDS.exists_fixed_of_johnsonM fano_isSDS (t := 2) (by decide) (by
    rw [hs, ZMod.card]
    have := Nat.le_of_dvd (johnsonM_pos _ _ _ _) hM
    have h1 : beta 7 3 1 3 = 1 := by decide +kernel
    rw [h1]
    omega)
  exact ⟨c, hc⟩

-- the row form refuses an existing set: the orbit exhaust of the Fano set fails
example : orbitExhaust [7] 3 1 2 3 = false := by decide +kernel

end SignedDifferenceSets.JohnsonA
