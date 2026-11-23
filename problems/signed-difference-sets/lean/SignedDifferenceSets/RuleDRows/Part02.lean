module

public import SignedDifferenceSets.RuleDRows.Part02S2
public import SignedDifferenceSets.RuleDRows.Part02S3
public import SignedDifferenceSets.Iso

/-!
# Rule D rows with the joined columns of the special coset (R85's N12632, N12633)

N12632, N12633 (225, 169, 69) on `(ZMod 5 × ZMod 5) × W`, `W = ZMod 9` or `ZMod 3 × ZMod 3`:
`Δ = (1, 3⁸)` (`Σ D = 125`, `ε₀ = −1`), both signs feasible for rule D alone; the columns of the
coset with `Δ = 1` admit no choice over the six directions (`jsearch`). `jointCheck` is split:
the option lists by `decide +kernel`, then `fsearch` (`RuleDFast`) per first option.
-/

@[expose] public section

namespace SignedDifferenceSets.RuleDRows.Part02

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






theorem case1 : jointCase 5 2 9 80 (125) (1) = true := by decide +kernel

theorem case2' : jointCase 5 2 9 80 (125) (-1) = true := Part02S2.case2

theorem case3' : jointCase 5 2 9 80 (-125) (1) = true := Part02S3.case3

theorem case4 : jointCase 5 2 9 80 (-125) (-1) = true := by decide +kernel

theorem chk169 : jointCheck 5 2 9 169 69 125 80 = true :=
  jointCheck_of (by norm_num) (by norm_num) (by norm_num) case1 case2' case3' case4

/-- N12632: no SDS (225, 169, 69) in `ZMod 5 × ZMod 45` (rule D, joined columns). -/
theorem n12632_not_hasSDS : ¬ HasSDS (ZMod 5 × ZMod 45) 169 69 := by
  rw [hasSDS_congr iso45]
  exact RuleD.not_hasSDS_joint (m := 2) (s := 125) (C := 80) (by norm_num) (by norm_num) not_dvd
    (by norm_num : 0 < 3) p9 MaRows.cycloFactsP5R1 sc9 cop9 sc5 (by simp [ZMod.card])
    (by rw [ZMod.card]; exact chk169)

/-- N12633: no SDS (225, 169, 69) in `ZMod 15 × ZMod 15` (rule D, joined columns). -/
theorem n12633_not_hasSDS : ¬ HasSDS (ZMod 15 × ZMod 15) 169 69 := by
  rw [hasSDS_congr iso15]
  exact RuleD.not_hasSDS_joint (m := 2) (s := 125) (C := 80) (by norm_num) (by norm_num) not_dvd
    (by norm_num : 0 < 1) p33 MaRows.cycloFactsP5R1 sc33 cop33 sc5
    (by simp [Fintype.card_prod, ZMod.card])
    (by rw [Fintype.card_prod, ZMod.card]; exact chk169)

end SignedDifferenceSets.RuleDRows.Part02
