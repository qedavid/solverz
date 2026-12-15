module

public import SignedDifferenceSets.RuleD
public import SignedDifferenceSets.Iso

/-!
# Rule D rows (contrast round 3, review R85)

`n = 100 = 5² · 2²` on `(ZMod 5 × ZMod 5) × W`, `W = ZMod 9` (from `ZMod 5 × ZMod 45`) or
`ZMod 3 × ZMod 3` (from `ZMod 15 × ZMod 15`); `5` and `2` are self-conjugate mod 9 and mod 3,
`2` mod 5. N12604, N12605 (225, 144, 44): `Δ = (4, 2⁸)`, no positive line, `P ≡ 3` needed;
N12704, N12705 (225, 193, 93): `Δ = (5, 3⁸)`, the same, `P ≡ 4` needed. `ruleDCheck` by
`decide +kernel`.
-/

@[expose] public section

namespace SignedDifferenceSets.RuleDRows.Part01

open RuleD

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `ZMod 5 × ZMod 45 ≃+ (ZMod 5 × ZMod 5) × ZMod 9`. -/
def iso45 : ZMod 5 × ZMod 45 ≃+ (ZMod 5 × ZMod 5) × ZMod 9 :=
  (AddEquiv.prodCongr (AddEquiv.refl _)
    (ZMod.chineseRemainder (by norm_num : Nat.Coprime 5 9)).toAddEquiv).trans
    AddEquiv.prodAssoc.symm

/-- `ZMod 15 × ZMod 15 ≃+ (ZMod 5 × ZMod 5) × (ZMod 3 × ZMod 3)`. -/
def iso15 : ZMod 15 × ZMod 15 ≃+ (ZMod 5 × ZMod 5) × (ZMod 3 × ZMod 3) :=
  (AddEquiv.prodCongr (ZMod.chineseRemainder (by norm_num : Nat.Coprime 5 3)).toAddEquiv
    (ZMod.chineseRemainder (by norm_num : Nat.Coprime 5 3)).toAddEquiv).trans
    (AddEquiv.prodProdProdComm _ _ _ _)

theorem two_dvd_iff (r : ℕ) (hr : r.Prime) (h : (r : ℤ) ∣ (2 : ℕ)) : r = 2 :=
  (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h)

theorem sc9 : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ (2 : ℕ) → ∃ i, 0 < i ∧ ∀ x : ZMod 9, r ^ i • x = -x :=
  fun r hr h => by rw [two_dvd_iff r hr h]; exact ⟨3, by norm_num, by decide⟩

theorem sc33 : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ (2 : ℕ) →
    ∃ i, 0 < i ∧ ∀ x : ZMod 3 × ZMod 3, r ^ i • x = -x :=
  fun r hr h => by rw [two_dvd_iff r hr h]; exact ⟨1, by norm_num, by decide⟩

theorem sc5 : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ (2 : ℕ) → ∃ i, 0 < i ∧ ∀ x : ZMod 5, r ^ i • x = -x :=
  fun r hr h => by rw [two_dvd_iff r hr h]; exact ⟨2, by norm_num, by decide⟩

theorem not_dvd : ¬ ((5 : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) := by decide

theorem p9 : ∀ x : ZMod 9, 5 ^ 3 • x = -x := by
  intro x
  rw [nsmul_eq_mul]
  push_cast
  revert x
  decide

theorem p33 : ∀ x : ZMod 3 × ZMod 3, 5 ^ 1 • x = -x := by decide

theorem cop9 : IsCoprime (Fintype.card (ZMod 9) : ℤ) ((5 : ℕ) * ((2 : ℕ) : ℤ)) := by
  rw [ZMod.card, Int.isCoprime_iff_gcd_eq_one]; rfl

theorem cop33 : IsCoprime (Fintype.card (ZMod 3 × ZMod 3) : ℤ) ((5 : ℕ) * ((2 : ℕ) : ℤ)) := by
  rw [Fintype.card_prod, ZMod.card, Int.isCoprime_iff_gcd_eq_one]; rfl

theorem chk144 : ruleDCheck 5 2 9 144 44 100 80 = true := by decide +kernel

theorem chk193 : ruleDCheck 5 2 9 193 93 145 80 = true := by decide +kernel

/-- N12604: no SDS (225, 144, 44) in `ZMod 5 × ZMod 45` (rule D). -/
theorem n12604_not_hasSDS : ¬ HasSDS (ZMod 5 × ZMod 45) 144 44 := by
  rw [hasSDS_congr iso45]
  exact RuleD.not_hasSDS (m := 2) (s := 100) (C := 80) (by norm_num) (by norm_num) not_dvd
    (by norm_num : 0 < 3) p9 MaRows.cycloFactsP5R1 sc9 cop9 sc5 (by simp [ZMod.card])
    (by rw [ZMod.card]; exact chk144)

/-- N12605: no SDS (225, 144, 44) in `ZMod 15 × ZMod 15` (rule D). -/
theorem n12605_not_hasSDS : ¬ HasSDS (ZMod 15 × ZMod 15) 144 44 := by
  rw [hasSDS_congr iso15]
  exact RuleD.not_hasSDS (m := 2) (s := 100) (C := 80) (by norm_num) (by norm_num) not_dvd
    (by norm_num : 0 < 1) p33 MaRows.cycloFactsP5R1 sc33 cop33 sc5
    (by simp [Fintype.card_prod, ZMod.card])
    (by rw [Fintype.card_prod, ZMod.card]; exact chk144)

/-- N12704: no SDS (225, 193, 93) in `ZMod 5 × ZMod 45` (rule D). -/
theorem n12704_not_hasSDS : ¬ HasSDS (ZMod 5 × ZMod 45) 193 93 := by
  rw [hasSDS_congr iso45]
  exact RuleD.not_hasSDS (m := 2) (s := 145) (C := 80) (by norm_num) (by norm_num) not_dvd
    (by norm_num : 0 < 3) p9 MaRows.cycloFactsP5R1 sc9 cop9 sc5 (by simp [ZMod.card])
    (by rw [ZMod.card]; exact chk193)

/-- N12705: no SDS (225, 193, 93) in `ZMod 15 × ZMod 15` (rule D). -/
theorem n12705_not_hasSDS : ¬ HasSDS (ZMod 15 × ZMod 15) 193 93 := by
  rw [hasSDS_congr iso15]
  exact RuleD.not_hasSDS (m := 2) (s := 145) (C := 80) (by norm_num) (by norm_num) not_dvd
    (by norm_num : 0 < 1) p33 MaRows.cycloFactsP5R1 sc33 cop33 sc5
    (by simp [Fintype.card_prod, ZMod.card])
    (by rw [Fintype.card_prod, ZMod.card]; exact chk193)

end SignedDifferenceSets.RuleDRows.Part01
