module

public import SignedDifferenceSets.Complement

/-!
# P2, general form: the complement bounds (C48)

`complement_bounds` (Thm. complement): an SDS `D` with sum `s`, `m = (k − s)/2` minus points,
`μ = v − 2s + λ` and a subgroup `E` of order `e` with `2x = 0` on `E` has
`m (m − 1) ≤ (v − e) ⌊μ/4⌋ + (e − 1) · 2 ⌊μ/8⌋` and
`2 a e m − v a (a + 1) ≤ e (e − 1) · 2 ⌊μ/8⌋` for every integer `a`.
The paper's `s ≥ 0` is not needed. Proof: `IsSDS.compBounds` on the elements of `E`.
-/

@[expose] public section

namespace SignedDifferenceSets.General

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- Thm. complement (C48). `Int` division by `4`, `8` is the floor. -/
theorem complement_bounds (hD : IsSDS k lam D) (E : AddSubgroup G)
    (hE : ∀ x ∈ E, 2 • x = 0) (a : ℤ) :
    let v : ℤ := Fintype.card G
    let s : ℤ := ∑ x, (D x : ℤ)
    let m : ℤ := (k - s) / 2
    let μ : ℤ := v - 2 * s + lam
    let e : ℤ := Nat.card E
    m * (m - 1) ≤ (v - e) * (μ / 4) + (e - 1) * (2 * (μ / 8)) ∧
      2 * a * e * m - v * a * (a + 1) ≤ e * (e - 1) * (2 * (μ / 8)) := by
  classical
  set F : Finset G := Finset.univ.filter (· ∈ E)
  have hF : F.card = Nat.card E := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := hD.compBounds (E := F) (by simp [F, E.zero_mem])
    (fun x hx y hy => by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
                         exact E.add_mem hx hy)
    (fun x hx => by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [← two_nsmul]; exact hE x hx) a
  rw [hF] at h
  exact h

end SignedDifferenceSets.General
