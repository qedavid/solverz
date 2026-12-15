module

public import SignedDifferenceSets.General.LineRules
public import SignedDifferenceSets.Tests.LineBlocks
public import SignedDifferenceSets.CosetOwnershipRows.Part00
public import SignedDifferenceSets.RuleDRows.Part01
public import SignedDifferenceSets.RuleDRows.Part02
public import SignedDifferenceSets.RuleDVecRows.Part01
public import SignedDifferenceSets.RuleTRows.Part01
public import SignedDifferenceSets.TanJoinRows.Part05
public import SignedDifferenceSets.ExemptRows.Part01

/-!
# Tests for the line rules without `CycloFacts` (`General/LineRules.lean`)

- `LineBlocks.IsSDS.fibreTypes`: on the `(50, 29, 4)` control `D50` (`Tests/LineBlocks.lean`,
  `q = 5`, `V = ℤ₂`) the fibre sums `5 · (1, 2)` force `Δ = (1, 2)`, and the classes add to `6`.
- Each `¬ HasSDS` wrapper kills a row of the library on its product group, with that row's
  certificates and no `CycloFacts`: N15494 and N50478 (ownership), N12604 (ruleD), N12632
  (joined columns), N7302 (enumerated contraction), N18316 (ruleT), N59855 (ruleT on a quotient),
  N37341 (the exemption).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralLineRules

open SignedDifferenceSets.FibreBlock SignedDifferenceSets.Tests.LineBlocks

/-! ### `LineBlocks.IsSDS.fibreTypes` -/

/-- On `D50`: `Δ = (1, 2)` and `Σ (a + b) = q + 1 = 6`. -/
example : ∃ Δ : Grp [2] → ℤ, Δ 0 = 1 ∧ Δ 1 = 2 := by
  obtain ⟨Δ, a, b, -, -, -, hT⟩ := General.LineBlocks.IsSDS.fibreTypes (q := 5) (i := 1)
    (by decide) isSDS_D50 (by norm_num) one_pos selfConj50 (fun j => (data50 j).toCls (ok50 j))
    (fun j => by fin_cases j <;> rfl) (fun j => linMap_surjective _ (ok50 j).2.1) ρ50
    (fun j y => linMap_snd (ok50 j).1 (by decide : MapOk [5, 10] [2] [[0, 1]]) (ok50 j).2.2.2.1 y)
    (by unfold Function.Surjective; decide +kernel) bracket50 (by simp)
  have h0 := hT 0
  have h1 := hT 1
  rw [fibre_sums50.1] at h0
  rw [fibre_sums50.2] at h1
  exact ⟨Δ, by push_cast at h0; omega, by push_cast at h1; omega⟩

/-! ### Prop. ownership -/

/-- N15494, `(245, 197, 1)` on `(ℤ₇ × ℤ₇) × ℤ₅`: the pigeonhole. -/
example : ¬ HasSDS ((ZMod 7 × ZMod 7) × ZMod 5) 197 1 :=
  General.CosetOwnership.not_hasSDS_pigeon (n' := 4) (i := 2) (by norm_num) (by norm_num)
    (by norm_num) CosetOwnershipRows.Part00.selfConj7 CosetOwnershipRows.Part00.support7
    CosetOwnershipRows.Part00.local7 (by simp [ZMod.card])

/-- N50478, `(425, 113, 13)` on `(ℤ₅ × ℤ₅) × ℤ₁₇`: `25 ∤ 113`. -/
example : ¬ HasSDS ((ZMod 5 × ZMod 5) × ZMod 17) 113 13 :=
  General.CosetOwnership.not_hasSDS_of_not_dvd (n' := 4) (i := 8) (by norm_num) (by norm_num)
    CosetOwnershipRows.Part00.selfConj5 CosetOwnershipRows.Part00.support5
    CosetOwnershipRows.Part00.local5 (by norm_num)

/-! ### Prop. ruleD -/

/-- N12604, `(225, 144, 44)` on `(ℤ₅ × ℤ₅) × ℤ₉`. -/
example : ¬ HasSDS ((ZMod 5 × ZMod 5) × ZMod 9) 144 44 :=
  General.RuleD.not_hasSDS (m := 2) (s := 100) (C := 80) (by norm_num) (by norm_num)
    RuleDRows.Part01.not_dvd (by norm_num : 0 < 3) RuleDRows.Part01.p9 RuleDRows.Part01.sc9
    RuleDRows.Part01.cop9 RuleDRows.Part01.sc5 (by simp [ZMod.card])
    (by rw [ZMod.card]; exact RuleDRows.Part01.chk144)

/-- N12632, `(225, 169, 69)` on `(ℤ₅ × ℤ₅) × ℤ₉`: the joined columns. -/
example : ¬ HasSDS ((ZMod 5 × ZMod 5) × ZMod 9) 169 69 :=
  General.RuleD.not_hasSDS_joint (m := 2) (s := 125) (C := 80) (by norm_num) (by norm_num)
    RuleDRows.Part02.not_dvd (by norm_num : 0 < 3) RuleDRows.Part02.p9 RuleDRows.Part02.sc9
    RuleDRows.Part02.cop9 RuleDRows.Part02.sc5 (by simp [ZMod.card])
    (by rw [ZMod.card]; exact RuleDRows.Part02.chk169)

/-- N7302, `(175, 151, 51)` on `(ℤ₅ × ℤ₅) × ℤ₇`: the enumerated contraction. -/
example : ¬ HasSDS ((ZMod 5 × ZMod 5) × ZMod 7) 151 51 :=
  General.RuleD.not_hasSDS_vec (m := 2) (by norm_num) (by norm_num) (by decide)
    (by norm_num : 0 < 3) RuleDVecRows.Part01.p7 RuleDVecRows.Part01.sc5
    RuleDVecRows.Part01.chk7302

/-! ### Prop. ruleT -/

/-- N18316, `(261, 165, 21)` on `(ℤ₃ × ℤ₃) × ℤ₂₉`. -/
example : ¬ HasSDS ((ZMod 3 × ZMod 3) × ZMod 29) 165 21 :=
  General.RuleT.not_hasSDS_sc (n' := 16) (i := 14) (M := 16) (t := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide +kernel) (by decide) (by norm_num)
    RuleTRows.Part01.selfConj_p3r29n16 rfl RuleTRows.Part01.labOK_p3r29n16
    RuleTRows.Part01.search_p3r29n16

/-- N59855, `(459, 442, 1)` on `ℤ₃ × ℤ₃ × ℤ₅₁` over `ℤ₃ × ℤ₁₇`. -/
example : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 51) 442 1 :=
  General.RuleTQuot.not_hasSDS_quot_sc (n := 441) (c := 9) (i := 8) (M := 49) (B := 6) (t := 37)
    (by norm_num) (by norm_num) TanJoinRows.psi_n59855 TanJoinRows.psi_n59855_surjective
    (by simp [ZMod.card]) (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
    (by decide +kernel) (by decide) (by norm_num) TanJoinRows.selfConj_p3r17M49B6 (by norm_num)
    (by norm_num) TanJoinRows.labOK_p3r17M49B6 TanJoinRows.search_p3r17M49B6

/-- N37341, `(369, 177, 33)` on `(ℤ₃ × ℤ₃) × ℤ₄₁`: the exemption. -/
example : ¬ HasSDS ((ZMod 3 × ZMod 3) × ZMod 41) 177 33 :=
  General.KroneckerExempt.not_hasSDS_sc_exempt (n' := 16) (i := 4) (M := 16) (t := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by decide) (by decide +kernel) (by decide) (by norm_num)
    ExemptRows.Part01.selfConj_p3r41n16 rfl ExemptRows.Part01.labOK_p3r41n16
    ExemptRows.Part01.search_p3r41n16

end SignedDifferenceSets.Tests.GeneralLineRules
