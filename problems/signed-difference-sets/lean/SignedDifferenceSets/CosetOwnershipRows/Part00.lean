module

public import SignedDifferenceSets.CosetOwnership
public import SignedDifferenceSets.Iso

/-!
# Coset ownership rows, part Part00 (G1e Angle 3, R82)

Rule A on `ZMod 7 × ZMod 35 ≃ (ZMod 7 × ZMod 7) × ZMod 5` (`n = 4 · 7²`, `7² ≡ −1 mod 5`):
N15494, N15500, N15546 and the undecided N15508, N15526. Rule B on
`ZMod 5 × ZMod 85 ≃ (ZMod 5 × ZMod 5) × ZMod 17` (`n = 4 · 5²`, `5⁸ ≡ −1 mod 17`, `25 ∤ k`):
N50478, N50482, N50680. The certificates `supportB`, `localB` by `decide +kernel`.
-/

@[expose] public section

namespace SignedDifferenceSets.CosetOwnershipRows.Part00

open CosetOwnership

instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `ZMod 7 × ZMod 35 ≃+ (ZMod 7 × ZMod 7) × ZMod 5`. -/
def iso7 : ZMod 7 × ZMod 35 ≃+ (ZMod 7 × ZMod 7) × ZMod 5 :=
  (AddEquiv.prodCongr (AddEquiv.refl _)
    (ZMod.chineseRemainder (by norm_num : Nat.Coprime 7 5)).toAddEquiv).trans
    AddEquiv.prodAssoc.symm

/-- `ZMod 5 × ZMod 85 ≃+ (ZMod 5 × ZMod 5) × ZMod 17`. -/
def iso5 : ZMod 5 × ZMod 85 ≃+ (ZMod 5 × ZMod 5) × ZMod 17 :=
  (AddEquiv.prodCongr (AddEquiv.refl _)
    (ZMod.chineseRemainder (by norm_num : Nat.Coprime 5 17)).toAddEquiv).trans
    AddEquiv.prodAssoc.symm

/-- The elements of `ZMod r` as a list. -/
def els (r : ℕ) : List (ZMod r) := (List.range r).map fun i => (i : ZMod r)

theorem support7 : SupportCert 7 4 (ZMod 5) :=
  supportCert_of_supportB (els := els 5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem local7 : LocalOk 7 4 (BothSigns 7) := localOk_both (m := 6) rfl (by decide +kernel)

theorem support5 : SupportCert 5 4 (ZMod 17) :=
  supportCert_of_supportB (els := els 17) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem local5 : LocalOk 5 4 (AllSigns 5) := localOk_all (m := 4) rfl (by decide +kernel)

theorem selfConj7 : ∀ x : ZMod 5, 7 ^ 2 • x = -x := by decide

theorem selfConj5 : ∀ x : ZMod 17, 5 ^ 8 • x = -x := by
  intro x
  rw [nsmul_eq_mul]
  push_cast
  revert x
  decide

namespace N15494

/-- N15494: no SDS (245, 197, 1) in `ZMod 7 × ZMod 35` (rule A). -/
theorem not_hasSDS : ¬ HasSDS (ZMod 7 × ZMod 35) 197 1 := by
  rw [hasSDS_congr iso7]
  exact not_hasSDS_pigeon (n' := 4) (i := 2) (by norm_num) (by norm_num) (by norm_num) selfConj7
    MaRows.cycloFactsP7R1 support7 local7 (by simp [ZMod.card])

end N15494

namespace N15500

/-- N15500: no SDS (245, 205, 9) in `ZMod 7 × ZMod 35` (rule A). -/
theorem not_hasSDS : ¬ HasSDS (ZMod 7 × ZMod 35) 205 9 := by
  rw [hasSDS_congr iso7]
  exact not_hasSDS_pigeon (n' := 4) (i := 2) (by norm_num) (by norm_num) (by norm_num) selfConj7
    MaRows.cycloFactsP7R1 support7 local7 (by simp [ZMod.card])

end N15500

namespace N15546

/-- N15546: no SDS (245, 229, 33) in `ZMod 7 × ZMod 35` (rule A). -/
theorem not_hasSDS : ¬ HasSDS (ZMod 7 × ZMod 35) 229 33 := by
  rw [hasSDS_congr iso7]
  exact not_hasSDS_pigeon (n' := 4) (i := 2) (by norm_num) (by norm_num) (by norm_num) selfConj7
    MaRows.cycloFactsP7R1 support7 local7 (by simp [ZMod.card])

end N15546

namespace N15508

/-- N15508: no SDS (245, 208, 12) in `ZMod 7 × ZMod 35` (rule A). -/
theorem not_hasSDS : ¬ HasSDS (ZMod 7 × ZMod 35) 208 12 := by
  rw [hasSDS_congr iso7]
  exact not_hasSDS_pigeon (n' := 4) (i := 2) (by norm_num) (by norm_num) (by norm_num) selfConj7
    MaRows.cycloFactsP7R1 support7 local7 (by simp [ZMod.card])

end N15508

namespace N15526

/-- N15526: no SDS (245, 224, 28) in `ZMod 7 × ZMod 35` (rule A). -/
theorem not_hasSDS : ¬ HasSDS (ZMod 7 × ZMod 35) 224 28 := by
  rw [hasSDS_congr iso7]
  exact not_hasSDS_pigeon (n' := 4) (i := 2) (by norm_num) (by norm_num) (by norm_num) selfConj7
    MaRows.cycloFactsP7R1 support7 local7 (by simp [ZMod.card])

end N15526

namespace N50478

/-- N50478: no SDS (425, 113, 13) in `ZMod 5 × ZMod 85` (rule B, `25 ∤ 113`). -/
theorem not_hasSDS : ¬ HasSDS (ZMod 5 × ZMod 85) 113 13 := by
  rw [hasSDS_congr iso5]
  exact not_hasSDS_of_not_dvd (n' := 4) (i := 8) (by norm_num) (by norm_num) selfConj5
    MaRows.cycloFactsP5R1 support5 local5 (by norm_num)

end N50478

namespace N50482

/-- N50482: no SDS (425, 121, 21) in `ZMod 5 × ZMod 85` (rule B, `25 ∤ 121`). -/
theorem not_hasSDS : ¬ HasSDS (ZMod 5 × ZMod 85) 121 21 := by
  rw [hasSDS_congr iso5]
  exact not_hasSDS_of_not_dvd (n' := 4) (i := 8) (by norm_num) (by norm_num) selfConj5
    MaRows.cycloFactsP5R1 support5 local5 (by norm_num)

end N50482

namespace N50680

/-- N50680: no SDS (425, 356, 256) in `ZMod 5 × ZMod 85` (rule B, `25 ∤ 356`). -/
theorem not_hasSDS : ¬ HasSDS (ZMod 5 × ZMod 85) 356 256 := by
  rw [hasSDS_congr iso5]
  exact not_hasSDS_of_not_dvd (n' := 4) (i := 8) (by norm_num) (by norm_num) selfConj5
    MaRows.cycloFactsP5R1 support5 local5 (by norm_num)

end N50680

end SignedDifferenceSets.CosetOwnershipRows.Part00
