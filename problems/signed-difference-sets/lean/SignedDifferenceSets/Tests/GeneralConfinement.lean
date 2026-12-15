module

public import SignedDifferenceSets.General.Confinement
public import SignedDifferenceSets.Multiplier

/-!
# Tests for thm. confinement and prop. levels as printed (`General/Confinement.lean`)

On `ℤ₉` (`p = 3`, `w = 1`, one level) with `t = 4` (`4 ≡ 1 (mod 3)`, `4 ≢ 1 (mod 9)`): the
parameters `(9, 8, 1)` pass the count (`s² = 16`), and `n = 7` has `4 ≡ 7² (mod 9)`, so `4` is in
the decomposition group of `7`. `exists_level` gives `y`, `mul_le_of_levels` (through
`mul_le_of_confined`) then asks `3 · 2 · 7 ≤ 3 · 8`: no SDS. The arithmetic helpers are checked
on `ℤ₁₂`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralConfinement

/-- `#{x : ℤ₁₂ | 3 ∣ x} = 4` and `#{z : ℤ₁₂ | 3 z = 0} = 3`. -/
example : (Finset.univ.filter fun x : ZMod 12 => 3 ∣ x.val).card = 4 ∧
    (Finset.univ.filter fun z : ZMod 12 => ((3 : ℕ) : ZMod 12) * z = 0).card = 3 :=
  ⟨General.card_filter_dvd_val (by norm_num) (by norm_num),
    General.card_natCast_mul_eq_zero (e := 4) (by norm_num) (by norm_num)⟩

/-- No SDS `(9, 8, 1)` in `ℤ₉`. -/
example : ¬ HasSDS (ZMod 9) 8 1 := by
  rintro ⟨D, hD⟩
  have hf : ∀ g, ∑ h, (D h : ℤ) * D (h + g) = (if g = 0 then ((7 : ℕ) : ℤ) else 0) + 1 :=
    fun g => by rw [hD.autocorr g]; norm_num
  have hf1 : ∀ h, (D h : ℤ) = -1 ∨ (D h : ℤ) = 0 ∨ (D h : ℤ) = 1 := fun h => by
    cases D h <;> simp
  have hdec : ∀ r : ℕ, r.Prime → r ∣ 7 →
      ∃ e : ℕ, 4 ≡ r ^ e [MOD 9 / r ^ (9 : ℕ).factorization r] := by
    intro r hr hr7
    obtain rfl : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 hr7
    rw [Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    exact ⟨2, by decide⟩
  obtain ⟨y, hy, hrel⟩ := General.exists_level (u := 9) (p := 3) (w := 1) (t := 4)
    (f := fun x => (D x : ℤ)) hf Nat.prime_three (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hdec (dvd_refl 1)
  have h := General.mul_le_of_levels (u := 9) (p := 3) (w := 1) (t := 4)
    (f := fun x => (D x : ℤ)) hf hf1 Nat.prime_three (by norm_num) (by norm_num) (by decide)
    (by decide) hy fun g hg x hx hxg => hrel x hx (by rw [hxg]; exact Nat.dvd_one.1 hg)
  norm_num at h

end SignedDifferenceSets.Tests.GeneralConfinement
