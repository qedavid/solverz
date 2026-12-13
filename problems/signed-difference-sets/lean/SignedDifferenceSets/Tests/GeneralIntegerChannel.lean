module

public import SignedDifferenceSets.General.IntegerChannel

/-!
# Tests for thm. intchannel as printed (`General/IntegerChannel.lean`)

Control: `E = ℤ₅ − 2[0]`, an SDS `(5, 5, 1)` (`n = 4`), with `u = p = 5`, `w = 1` (one level),
`t = 2` (a primitive root mod `5`, `≡ 1 (mod 1)`, and `2 = 2¹` is in the decomposition group of
`2`). Every hypothesis of `exists_level_sign` holds. `χ_a(E) = −2` for `a ≠ 0`, so `ε = 1` and
`y = 0` serve the level, and `le_of_channel` gives `n = 4 ≤ 4 w = 4`: the bound is attained.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralIntegerChannel

/-- `E = ℤ₅ − 2[0]`. -/
def e (x : ZMod 5) : ℤ := if x = 0 then -1 else 1

theorem autocorr_e : ∀ g, ∑ h, e h * e (h + g) = (if g = 0 then ((4 : ℕ) : ℤ) else 0) + 1 := by
  decide

theorem vals_e : ∀ h, e h = -1 ∨ e h = 0 ∨ e h = 1 := by decide

/-- `χ_a(E) = −2` for `a ≠ 0`. -/
theorem chi_e (a : ZMod 5) (ha : a ≠ 0) : Descent.chi a e = -2 := by
  have h1 : ∀ h : ZMod 5, ((e h : ℤ) : ℂ) * ZMod.stdAddChar (a * h) =
      ZMod.stdAddChar (h * a) - if h = 0 then 2 else 0 := by
    intro h
    by_cases h0 : h = 0
    · subst h0
      norm_num [e]
    · simp [e, h0, mul_comm]
  rw [Descent.chi, Finset.sum_congr rfl fun h _ => h1 h, Finset.sum_sub_distrib,
    Descent.sum_stdAddChar_mul]
  simp [ha]

theorem prim2 : IsPrimitiveRoot ((2 : ℕ) : ZMod 5) (5 - 1) :=
  IsPrimitiveRoot.mk_of_lt _ (by norm_num) (by decide) fun l hl0 hl4 => by
    interval_cases l <;> decide

theorem mul_two_ne_zero : ∀ x : ZMod 5, x ≠ 0 → x * ((2 : ℕ) : ZMod 5) ≠ 0 := by decide

theorem dec2 : ∀ r : ℕ, r.Prime → r ∣ 4 →
    ∃ e : ℕ, 2 ≡ r ^ e [MOD 5 / r ^ (5 : ℕ).factorization r] := by
  intro r hr hr4
  obtain rfl : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1
    (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 from hr4))
  rw [Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  exact ⟨1, by decide⟩

/-- The first part applies to `E`. -/
example : ∃ (ε : ℤ) (y : ZMod 5), (ε = 1 ∨ ε = -1) ∧ ∀ x : ZMod 5, ¬ 5 ∣ x.val →
    Descent.chi (x * ((2 : ℕ) : ZMod 5)) e = ε * ZMod.stdAddChar (x * y) * Descent.chi x e := by
  obtain ⟨ε, y, hε, -, hrel⟩ := General.exists_level_sign (u := 5) (p := 5) (w := 1) (t := 2)
    autocorr_e Nat.prime_five (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    prim2 dec2 (dvd_refl 1)
  exact ⟨ε, y, hε, fun x hx => hrel x hx (Nat.gcd_one_right _)⟩

/-- The second part on `E`: `ε = 1`, `y = 0`, and `n = 4 ≤ 4`. -/
example : 4 ≤ 4 * 1 :=
  General.le_of_channel (u := 5) (p := 5) (w := 1) (t := 2) (y := 0) autocorr_e vals_e
    Nat.prime_five (by norm_num) (by norm_num) (by norm_num) (by decide) prim2 (by simp)
    fun _ _ x hx _ => by
      have hx0 : x ≠ 0 := fun h => hx (by rw [h, ZMod.val_zero]; exact dvd_zero 5)
      rw [chi_e _ (mul_two_ne_zero x hx0), chi_e _ hx0, mul_zero, AddChar.map_zero_eq_one,
        one_mul]

end SignedDifferenceSets.Tests.GeneralIntegerChannel
