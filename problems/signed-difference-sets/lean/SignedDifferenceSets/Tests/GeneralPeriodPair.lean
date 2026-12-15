module

public import SignedDifferenceSets.General.PeriodPair

/-!
# Tests for thm. periodpair as printed (`General/PeriodPair.lean`)

Rows of `PeriodPairRows` through the printed hypotheses, which come from the decided checks by
`checkA_sound`, `checkB_sound` and `admissible_iff`:

- N626, `(63, 38, 1)` on `ℤ₃² × ℤ₇`, `p = 37` (`37 ≡ 2`, powers `{1, 2, 4}`), first alternative;
- N23729, `(297, 185, 4)` on `ℤ₃³ × ℤ₁₁`, `p = 181` (`181 ≡ 5`, powers `{1, 3, 4, 5, 9}`), second
  alternative (`4p − 11 N₀ ≥ 625 > 16 · 27`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralPeriodPair

open SignedDifferenceSets.PeriodPair

/-- The powers of `37` mod `7` are the nonzero squares. -/
theorem sq37 : ∀ a : ZMod 7, (∃ i : ℕ, ((37 : ℕ) : ZMod 7) ^ i = a) ↔ (a ≠ 0 ∧ ∃ b, a = b * b) := by
  have h3 : ((37 : ℕ) : ZMod 7) ^ 3 = 1 := by decide
  have hfin : ∀ a : ZMod 7, (∃ i < 3, ((37 : ℕ) : ZMod 7) ^ i = a) ↔
      (a ≠ 0 ∧ ∃ b, a = b * b) := by decide +kernel
  intro a
  rw [← hfin a]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i % 3, Nat.mod_lt _ (by norm_num), ?_⟩
    conv_rhs => rw [← Nat.mod_add_div i 3, pow_add, pow_mul, h3, one_pow, mul_one]
  · rintro ⟨i, -, hi⟩
    exact ⟨i, hi⟩

/-- The powers of `181` mod `11` are the nonzero squares. -/
theorem sq181 : ∀ a : ZMod 11, (∃ i : ℕ, ((181 : ℕ) : ZMod 11) ^ i = a) ↔
    (a ≠ 0 ∧ ∃ b, a = b * b) := by
  have h5 : ((181 : ℕ) : ZMod 11) ^ 5 = 1 := by decide
  have hfin : ∀ a : ZMod 11, (∃ i < 5, ((181 : ℕ) : ZMod 11) ^ i = a) ↔
      (a ≠ 0 ∧ ∃ b, a = b * b) := by decide +kernel
  intro a
  rw [← hfin a]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i % 5, Nat.mod_lt _ (by norm_num), ?_⟩
    conv_rhs => rw [← Nat.mod_add_div i 5, pow_add, pow_mul, h5, one_pow, mul_one]
  · rintro ⟨i, -, hi⟩
    exact ⟨i, hi⟩

theorem checkA37 : checkA 37 7 4 = true := by decide +kernel

theorem checkB181 : checkB 181 11 625 = true := by decide +kernel

/-- N626: no SDS `(63, 38, 1)` in `ℤ₃² × ℤ₇` (first alternative). -/
example : ¬ HasSDS ((ZMod 3 × ZMod 3) × ZMod 7) 38 1 :=
  General.not_hasSDS_periodPair (by decide) (Or.inl rfl) (p := 37) (by norm_num) (by norm_num)
    (by norm_num) (by rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]; norm_num)
    sq37 (Or.inl fun c d N₀ hcd h1 h2 => (checkA_sound checkA37).1 N₀
      ((General.admissible_iff (by norm_num)).2 ⟨h1, h2⟩) (by omega) c d hcd)

/-- N23729: no SDS `(297, 185, 4)` in `ℤ₃³ × ℤ₁₁` (second alternative). -/
example : ¬ HasSDS ((ZMod 3 × ZMod 3 × ZMod 3) × ZMod 11) 185 4 :=
  General.not_hasSDS_periodPair (by decide) (Or.inr rfl) (p := 181) (by norm_num) (by norm_num)
    (by norm_num)
    (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
      norm_num)
    sq181 (Or.inr fun N₀ h1 h2 => by
      have := checkB_sound checkB181 ((General.admissible_iff (by norm_num)).2 ⟨h1, h2⟩)
        (by omega)
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
      omega)

end SignedDifferenceSets.Tests.GeneralPeriodPair
