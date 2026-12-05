module

public import SignedDifferenceSets.Contraction

/-!
# P2, general forms: a surjective homomorphism has `|G| = |ker φ| · |H|`
-/

@[expose] public section

namespace SignedDifferenceSets.General

/-- A surjective homomorphism has `|G| = |ker| · |H|`. -/
theorem card_eq_fibre_mul {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    [DecidableEq H] {φ : G →+ H} (hφ : Function.Surjective φ) :
    Fintype.card G = (fibre φ 0).card * Fintype.card H := by
  have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := φ) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.card_univ] at hsum
  change Fintype.card G = ∑ b, (fibre φ b).card at hsum
  rw [Finset.sum_congr rfl fun h' _ => card_fibre hφ h', Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm] at hsum
  exact hsum

end SignedDifferenceSets.General
