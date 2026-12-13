module

public import SignedDifferenceSets.General.CosetWeights

/-!
# Tests for thm. defect as printed (`General/CosetWeights.lean`)

- `not_hasSDS_of_cosetWeights` kills row N3001, `(120, 60, 24)` on `ℤ₂ × ℤ₆₀`, with
  MaCosetCounts' certificate: `H = ℤ₃ × (ℤ₂ × ℤ₁₀)` (`p = 3`, `J = 0`, `3² ≡ −1` on `K`),
  `c = 2`, `b = 1`, `s = 54`, weights `(0, −9, 1, −3, 9, 0)` (total `−18`). The printed row
  inequality comes from the decided `typesOk` by `row_of_typesOk`.
- `typesOk_of_forall` and `row_of_typesOk` are inverse: the Boolean check on N3001's weights
  comes back from the printed inequality.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralCosetWeights

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- `K = ℤ₂ × ℤ₁₀`. -/
abbrev K := ZMod 2 × ZMod 10

/-- `G = ℤ₂ × ℤ₆₀`. -/
abbrev G := ZMod 2 × ZMod 60

/-- `(a, b) ↦ (b mod 3, a, b mod 10)`. -/
def φ : G →+ ZMod (3 ^ 0 * 3) × K :=
  ((ZMod.castHom (by norm_num : 3 ^ 0 * 3 ∣ 60) (ZMod (3 ^ 0 * 3))).toAddMonoidHom.comp
      (AddMonoidHom.snd _ _)).prod
    ((AddMonoidHom.fst _ _).prod
      ((ZMod.castHom (by norm_num : 10 ∣ 60) (ZMod 10)).toAddMonoidHom.comp
        (AddMonoidHom.snd _ _)))

theorem surj_φ : Function.Surjective φ := by
  unfold Function.Surjective
  decide +kernel

/-- N3001's type check. -/
theorem types3001 : typesOk ⟨0, -9, 1, -3, 9, 0⟩ 3 (((3 : ℕ) : ℤ) ^ 1) ((2 : ℕ) : ℤ) 72 = true := by
  decide +kernel

/-- N3001: no SDS `(120, 60, 24)` in `ℤ₂ × ℤ₆₀`. -/
example : ¬ HasSDS G 60 24 :=
  General.not_hasSDS_of_cosetWeights (p := 3) (J := 0) (i := 2) (b := 1) (c := 2) (s := 54)
    (w₀ := 0) (w₁ := -9) (w₂ := 1) (w₃ := -3) (wA := 9) (wM := 0) surj_φ
    (by simp [Fintype.card_prod, ZMod.card]) (by norm_num) (by decide) (by norm_num)
    (by norm_num [Fintype.card_prod, ZMod.card]) (by norm_num) le_rfl
    (fun y hy hq hd => General.row_of_typesOk (by norm_num) types3001 y hy hq
      (le_of_le_of_eq hd (by norm_num)))
    (by norm_num [Fintype.card_prod, ZMod.card])

/-- Round trip: the printed inequality gives the type check back. -/
example : typesOk ⟨0, -9, 1, -3, 9, 0⟩ 3 (((3 : ℕ) : ℤ) ^ 1) ((2 : ℕ) : ℤ) 72 = true :=
  General.typesOk_of_forall (by norm_num) fun y hy hq hd => typesOk_sound types3001
    (by norm_num) y hy hq hd

end SignedDifferenceSets.Tests.GeneralCosetWeights
