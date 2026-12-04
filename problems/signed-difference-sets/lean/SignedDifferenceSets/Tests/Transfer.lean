module

public import SignedDifferenceSets.Transfer.Basic

/-!
# Tests for the transfer theorems

The hypotheses are satisfiable and the conclusions are not vacuous: CW(4, 4) `![-1, 1, 1, 1]` in
`ZMod 4` is cross-constant over `{0, 2}` (its two coset pieces `(-1, 1)` and `(1, 1)` have
disjoint character supports on `ZMod 2`), its coset sums are `0, 2, 0, 2`, and the flat transfer
carries it to `ZMod 2 × ZMod 2`. The condition is not empty: `![1, 1, 0, 0]` fails it.
-/

@[expose] public section

namespace SignedDifferenceSets.Transfer.Tests

/-- CW(4, 4) in `ZMod 4`. -/
def cw44 : ZMod 4 → SignType := fun x => ![-1, 1, 1, 1] x

theorem isSDS_cw44 : IsSDS 4 0 cw44 := by
  unfold IsSDS
  decide

/-- `{0, 2} ≤ ZMod 4`. -/
def two4 : AddSubgroup (ZMod 4) where
  carrier := {x | x = 0 ∨ x = 2}
  add_mem' := by
    intro a b
    simp only [Set.mem_ofPred_eq]
    revert a b
    decide
  zero_mem' := Or.inl rfl
  neg_mem' := by
    intro a
    simp only [Set.mem_ofPred_eq]
    revert a
    decide

instance : DecidablePred (· ∈ two4) := fun x =>
  show Decidable (x = 0 ∨ x = 2) from inferInstance

theorem crossConst_cw44 : CrossConst two4 cw44 := by
  unfold CrossConst
  decide

/-- Not every sign vector is cross-constant. -/
theorem not_crossConst : ¬ CrossConst two4 (fun x : ZMod 4 => ![1, 1, 0, 0] x) := by
  unfold CrossConst
  decide

/-- `{0} × ZMod 2 ≤ ZMod 2 × ZMod 2`. -/
def snd2 : AddSubgroup (ZMod 2 × ZMod 2) where
  carrier := {x | x.1 = 0}
  add_mem' := by
    intro a b
    simp only [Set.mem_ofPred_eq]
    revert a b
    decide
  zero_mem' := rfl
  neg_mem' := by
    intro a
    simp only [Set.mem_ofPred_eq]
    revert a
    decide

/-- `{0, 2} ≃+ {0} × ZMod 2`. -/
def phi : two4 ≃+ snd2 where
  toFun x := ⟨(0, if (x : ZMod 4) = 0 then 0 else 1), rfl⟩
  invFun y := ⟨if y.1.2 = 0 then 0 else 2, by
    change (if y.1.2 = 0 then (0 : ZMod 4) else 2) = 0 ∨ (if y.1.2 = 0 then (0 : ZMod 4) else 2) = 2
    split_ifs <;> simp⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl <;> rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, hy⟩
    have ha : a = 0 := hy
    subst ha
    apply Subtype.ext
    have key : ∀ b : ZMod 2,
        ((0 : ZMod 2), if (if b = 0 then (0 : ZMod 4) else 2) = 0 then (0 : ZMod 2) else 1) =
          (0, b) := by decide
    exact key b
  map_add' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

/-- The flat transfer at work: an SDS (4, 4, 0) in `ZMod 2 × ZMod 2` from CW(4, 4) in `ZMod 4`. -/
theorem hasSDS_klein : HasSDS (ZMod 2 × ZMod 2) 4 0 :=
  hasSDS_of_flat isSDS_cw44 crossConst_cw44 snd2 phi rfl 1 0 (by
    intro x hx
    unfold cosetSum
    revert x
    decide)

end SignedDifferenceSets.Transfer.Tests
