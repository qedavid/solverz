module

public import SignedDifferenceSets.Iso

/-!
# The fold (P2, `rem:fold`)

A difference set `D` on `ZMod 2 × H`, parameters `(2|H|, k, λ)`, folds to the SDS
`X(h) = D(0, h) − D(1, h)` on `H` with parameters `(|H|, k − λ, 0)`: the shifts `(0, g)` and
`(1, g)` both have `λ` coincidences, and `X X⁽⁻¹⁾` at `g` is their difference; the support of
`X` has `k − λ` elements, the shift `(1, 0)` counting the `h` with both `D(0, h)`, `D(1, h)` set.
A difference set is an SDS with no `−1` (`IsDS`).
-/

@[expose] public section

namespace SignedDifferenceSets

/-- `D` is a difference set with parameters (|G|, k, λ): an SDS with no value `−1`. -/
def IsDS {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (lam : ℤ) (D : G → SignType) : Prop :=
  IsSDS k lam D ∧ ∀ x, D x ≠ -1

/-- The group `G` has a difference set with parameters (|G|, k, λ). -/
def HasDS (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) (lam : ℤ) : Prop :=
  ∃ D : G → SignType, IsDS k lam D

variable {H : Type*} [AddCommGroup H] [Fintype H] {k : ℕ} {lam : ℤ}

/-- A difference set carried along an isomorphism is a difference set. -/
theorem IsDS.comp_addEquiv {G G' : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup G']
    [Fintype G'] {D : G → SignType} (hD : IsDS k lam D) (e : G' ≃+ G) : IsDS k lam (D ∘ e) :=
  ⟨hD.1.comp_addEquiv e, fun x => hD.2 (e x)⟩

/-- The fold of `D` on `ZMod 2 × H`: `h ↦ D(0, h) − D(1, h)`, as the sign of that difference. -/
def fold (D : ZMod 2 × H → SignType) (h : H) : SignType :=
  SignType.sign ((D (0, h) : ℤ) - (D (1, h) : ℤ))

omit [AddCommGroup H] [Fintype H] in
/-- Without the value `−1`, the fold is the difference itself. -/
theorem coe_fold {D : ZMod 2 × H → SignType} (hD : ∀ x, D x ≠ -1) (h : H) :
    (fold D h : ℤ) = D (0, h) - D (1, h) := by
  have h0 := hD (0, h)
  have h1 := hD (1, h)
  unfold fold
  rcases hx : D (0, h) with _ | _ | _ <;> rcases hy : D (1, h) with _ | _ | _ <;> simp_all

namespace Fold

omit [AddCommGroup H] in
/-- A sum over `ZMod 2 × H`, split by the first coordinate. -/
theorem sum_zmod_two_prod (f : ZMod 2 × H → ℤ) :
    ∑ x, f x = ∑ y, f (0, y) + ∑ y, f (1, y) := by
  rw [Fintype.sum_prod_type]
  exact Fin.sum_univ_two _

/-- A sign vector's support size is its sum of squares. -/
theorem card_ne_zero_eq_sum_sq {G : Type*} [Fintype G] (E : G → SignType) :
    (((Finset.univ.filter fun x => E x ≠ 0).card : ℕ) : ℤ) = ∑ x, (E x : ℤ) * (E x : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by cases E x <;> simp

theorem one_ne_zero_zmod_two : (1 : ZMod 2) ≠ 0 := by decide

theorem one_add_one_zmod_two : (1 : ZMod 2) + 1 = 0 := by decide

/-- The signed count of the shift `(c, g)`, split into the two cosets of `H`. -/
theorem shift_sum (D : ZMod 2 × H → SignType) (c : ZMod 2) (g : H) :
    ∑ x, (D x : ℤ) * (D (x + (c, g)) : ℤ) =
      ∑ y, (D (0, y) : ℤ) * (D (c, y + g) : ℤ) + ∑ y, (D (1, y) : ℤ) * (D (1 + c, y + g) : ℤ) := by
  rw [sum_zmod_two_prod]
  simp only [Prod.mk_add_mk, zero_add]

end Fold

open Fold in
/-- The support of the fold of a difference set has `k − λ` elements. -/
theorem IsDS.card_fold {D : ZMod 2 × H → SignType} (hD : IsDS k lam D) :
    (((Finset.univ.filter fun h => fold D h ≠ 0).card : ℕ) : ℤ) = k - lam := by
  obtain ⟨⟨hcard, hsum⟩, hneg⟩ := hD
  have hk : (k : ℤ) = ∑ x, (D x : ℤ) * (D x : ℤ) := by
    rw [← hcard, card_ne_zero_eq_sum_sq]
  have hl := hsum (1, 0) fun h => one_ne_zero_zmod_two (congrArg Prod.fst h)
  rw [shift_sum, one_add_one_zmod_two] at hl
  simp only [add_zero] at hl
  rw [sum_zmod_two_prod] at hk
  rw [card_ne_zero_eq_sum_sq]
  simp only [coe_fold hneg]
  have e : ∀ y, ((D (0, y) : ℤ) - D (1, y)) * ((D (0, y) : ℤ) - D (1, y)) =
      (D (0, y) : ℤ) * D (0, y) + (D (1, y) : ℤ) * D (1, y) -
        ((D (0, y) : ℤ) * D (1, y) + (D (1, y) : ℤ) * D (0, y)) := fun y => by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hk hl ⊢
  linarith

/-- A difference set has `λ ≤ k`. -/
theorem IsDS.lam_le {D : ZMod 2 × H → SignType} (hD : IsDS k lam D) : lam ≤ k := by
  have := hD.card_fold
  omega

open Fold in
/-- **The fold**: a difference set with parameters `(2|H|, k, λ)` on `ZMod 2 × H` folds to an SDS
with parameters `(|H|, k − λ, 0)` on `H`. -/
theorem IsDS.isSDS_fold {D : ZMod 2 × H → SignType} (hD : IsDS k lam D) :
    IsSDS (k - lam).toNat 0 (fold D) := by
  refine ⟨by rw [← hD.card_fold, Int.toNat_natCast], fun g hg => ?_⟩
  obtain ⟨⟨-, hsum⟩, hneg⟩ := hD
  have h0 := hsum (0, g) fun h => hg (congrArg Prod.snd h)
  have h1 := hsum (1, g) fun h => hg (congrArg Prod.snd h)
  rw [shift_sum] at h0 h1
  rw [one_add_one_zmod_two] at h1
  rw [add_zero] at h0
  simp only [coe_fold hneg]
  have e : ∀ y, ((D (0, y) : ℤ) - D (1, y)) * ((D (0, y + g) : ℤ) - D (1, y + g)) =
      (D (0, y) : ℤ) * D (0, y + g) + (D (1, y) : ℤ) * D (1, y + g) -
        ((D (0, y) : ℤ) * D (1, y + g) + (D (1, y) : ℤ) * D (0, y + g)) := fun y => by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h0 h1 ⊢
  linarith

/-- The fold, existence form: a difference set on `ZMod 2 × H` gives an SDS `(k − λ, 0)` on `H`. -/
theorem HasDS.hasSDS_fold (h : HasDS (ZMod 2 × H) k lam) : HasSDS H (k - lam).toNat 0 :=
  let ⟨D, hD⟩ := h
  ⟨fold D, hD.isSDS_fold⟩

/-- The fold with natural parameters: `HasDS (ZMod 2 × H) k λ → HasSDS H (k − λ) 0`. -/
theorem HasDS.hasSDS_fold_nat {l : ℕ} (h : HasDS (ZMod 2 × H) k l) : HasSDS H (k - l) 0 := by
  obtain ⟨D, hD⟩ := h
  have hle := hD.lam_le
  have he : ((k : ℤ) - l).toNat = k - l := by omega
  exact ⟨fold D, he ▸ hD.isSDS_fold⟩

/-- The fold on any group `G ≃+ ZMod 2 × H`. -/
theorem HasDS.hasSDS_fold_of_addEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    (e : G ≃+ ZMod 2 × H) (h : HasDS G k lam) : HasSDS H (k - lam).toNat 0 :=
  let ⟨D, hD⟩ := h
  HasDS.hasSDS_fold ⟨D ∘ e.symm, hD.comp_addEquiv e.symm⟩

end SignedDifferenceSets
