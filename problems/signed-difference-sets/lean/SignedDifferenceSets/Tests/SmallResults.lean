module

public import SignedDifferenceSets.DescentStandard
public import SignedDifferenceSets.MaEdgeCyclic
public import SignedDifferenceSets.PairsOfQuotients
public import SignedDifferenceSets.McFarlandGeneral

/-!
# Tests for the four small results of P2

- Descent (`IsSDS.isSDS_of_contract_eq`): `D = (1, 1, 1, −1)` is an SDS `(4, 4, 0)` in `ℤ₄`; its
  contraction to `ℤ₂` is `(2, 0) = 0 · H + 2 E` with `E = (1, 0)`, and the theorem returns
  `n₁ = 1`, `λ' = 0`, `k' = 1`: `E` is the trivial difference set `{0}`.
- Cyclic Sylow (`exists_surjective_zmod`, `IsSDS.prime_dvd_lam_of_cyclic_sylow`): the hypotheses
  hold for `ℤ₁₂`, `p = 2`, `j = 2`, `m = 3` (the element `3` has order `4`); on `ℤ₄` the SDS above
  has `λ = 0`, `4 ∣ n`, and the theorem gives `2 ∣ 0`.
- Pairs (`pair_passes`): on `ℤ₄` the hypothesis `K₁ ⊓ K₂ ≠ ⊥ ∨ K₁ ⊔ K₂ = ⊤` holds for
  `K₁ = K₂ = ⟨2⟩`.
- McFarland's general form (`TrivialSolutions`): `ℤ₁` has only trivial solutions for `m = 1`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.SmallResults

/-- `(1, 1, 1, −1)` on `ℤ₄`. -/
def d4 : ZMod 4 → SignType := ![1, 1, 1, -1]

theorem isSDS_d4 : IsSDS 4 0 d4 := by
  unfold IsSDS
  decide

/-- The reduction `ℤ₄ → ℤ₂`. -/
def red : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

theorem red_surjective : Function.Surjective red := ZMod.ringHom_surjective _

/-- `E = (1, 0)`. -/
def e2 : ZMod 2 → SignType := ![1, 0]

theorem contract_d4 : ∀ x, contract red d4 x = 0 + 2 * e2 x := by decide

/-- The descent returns `n₁ = 1`, `λ' = 0`, `k' = 1`. -/
example : ∃ k' : ℕ, k' = 1 ∧ IsSDS k' 0 e2 := by
  obtain ⟨n₁, lam', hn, hl, k', hk', hE⟩ :=
    DividedDescent.IsSDS.isSDS_of_contract_eq isSDS_d4 red red_surjective (c := 2) (by simp)
      ⟨1, by decide⟩ (by norm_num) contract_d4
  have hs : ∑ x, (d4 x : ℤ) = 2 := by decide
  rw [hs] at hl
  norm_num at hn hl
  subst hn hl
  exact ⟨k', by omega, hE⟩

/-- The cyclic-Sylow hypotheses hold for `ℤ₁₂`, `p = 2`. -/
example : ∃ ψ : ZMod 12 →+ ZMod (2 ^ 2), Function.Surjective ψ :=
  General.exists_surjective_zmod (m := 3) Nat.prime_two (by simp) (by decide)
    (g := (3 : ZMod 12)) (by rw [show (3 : ZMod 12) = ((3 : ℕ) : ZMod 12) from rfl,
      ZMod.addOrderOf_coe _ (by norm_num)]; norm_num)

/-- On `ℤ₄` (`p = 2`, `j = 2`, `m = 1`), `(4, 4, 0)` gives `2 ∣ λ = 0`. -/
example : (2 : ℤ) ∣ 0 :=
  General.IsSDS.prime_dvd_lam_of_cyclic_sylow (j := 2) (m := 1) Nat.prime_two isSDS_d4 le_rfl
    (by simp) (by decide) ⟨1, by rw [show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
      ZMod.addOrderOf_coe _ (by norm_num)]; norm_num⟩ (by norm_num)

/-- The pair condition for `K₁ = K₂ = ⟨2⟩` in `ℤ₄`. -/
example : (AddSubgroup.zmultiples (2 : ZMod 4)) ⊓ AddSubgroup.zmultiples 2 ≠ ⊥ ∨
    (AddSubgroup.zmultiples (2 : ZMod 4)) ⊔ AddSubgroup.zmultiples 2 = ⊤ := by
  left
  rw [inf_idem, Ne, AddSubgroup.zmultiples_eq_bot]
  decide

/-- `ℤ₁` has only trivial solutions for `m = 1`. -/
example : MF.TrivialSolutions (ZMod 1) 1 := by
  intro X hX
  refine ⟨0, X 0, ?_, fun y => ?_⟩
  · have h := hX 0
    rw [Fintype.sum_subsingleton _ 0] at h
    simp only [add_zero, mul_one, ↓reduceIte] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h1 | h1 <;> simp [h1]
  · rw [Subsingleton.elim y 0]
    simp

end SignedDifferenceSets.Tests.SmallResults
