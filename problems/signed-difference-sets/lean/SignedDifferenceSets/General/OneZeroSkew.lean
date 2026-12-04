module

public import SignedDifferenceSets.FullWeight

/-!
# P2, general form: one zero and `n ≡ 3 (mod 4)` (prop. onezero (b), R144 F1)

An SDS `(v, v − 1, λ)` with its zero at `0` and `n = v − 1 − λ ≡ 3 (mod 4)`: at `g ≠ 0` its
autocorrelation (`FullWeight.autocorr_eq`) reads `2 (e(g) + e(−g)) ≡ λ − v + 2 = 1 − n ≡ 2
(mod 4)`, so exactly one of `g`, `−g` is a minus point (`e_add_e_neg`). Hence `D^(−1) = −D`,
`s = 0`, `v − 1 = 2|E|` (`v` odd), and `s² = (v − 1)(1 + λ)` with `v ≥ 2` gives `λ = −1`
(`IsSDS.skew_of_oneZero`). No `n > 0` is needed.
-/

@[expose] public section

namespace SignedDifferenceSets.General

open FullWeight

variable {G : Type} [AddCommGroup G] [Fintype G] {lam : ℤ} {D : G → SignType}

/-- With its zero at `0` and `n ≡ 3 (mod 4)`, exactly one of `g ≠ 0` and `−g` is a minus point. -/
theorem e_add_e_neg (hD : IsSDS (Fintype.card G - 1) lam D) (h0 : D 0 = 0)
    (h4 : ((Fintype.card G : ℤ) - 1 - lam) % 4 = 3) {g : G} (hg : g ≠ 0) :
    e D g + e D (-g) = 1 := by
  have ha := autocorr_eq hD h0 hg
  rcases e_mem D g with h1 | h1 <;> rcases e_mem D (-g) with h2 | h2 <;> rw [h1, h2] at ha ⊢ <;>
    omega

/-- With its zero at `0` and `n ≡ 3 (mod 4)`: `D(−x) = −D(x)`, `v` odd and `λ = −1`. -/
theorem skew_of_zero (hD : IsSDS (Fintype.card G - 1) lam D) (h0 : D 0 = 0)
    (hv : 2 ≤ Fintype.card G) (h4 : ((Fintype.card G : ℤ) - 1 - lam) % 4 = 3) :
    (∀ x, (D (-x) : ℤ) = -(D x : ℤ)) ∧ Odd (Fintype.card G) ∧ lam = -1 := by
  classical
  have hskew (x : G) : (D (-x) : ℤ) = -(D x : ℤ) := by
    by_cases hx : x = 0
    · rw [hx, neg_zero, h0, SignType.coe_zero, neg_zero]
    · have h3 := e_add_e_neg hD h0 h4 hx
      rw [coe_eq hD h0 x, coe_eq hD h0 (-x), ite_eq_right hx, ite_eq_right (neg_ne_zero.2 hx)]
      linarith
  have hs0 : ∑ x, (D x : ℤ) = 0 := by
    have hn : ∑ x, (D (-x) : ℤ) = ∑ x, (D x : ℤ) :=
      Fintype.sum_equiv (Equiv.neg G) _ _ fun _ => rfl
    simp only [hskew, Finset.sum_neg_distrib] at hn
    linarith
  have ht := sum_eq hD h0
  have hsq := sum_sq hD
  rw [hs0, Nat.cast_sub (by omega : 1 ≤ Fintype.card G), Nat.cast_one] at hsq
  refine ⟨hskew, Nat.odd_iff.2 (by omega), ?_⟩
  have h : ((Fintype.card G : ℤ) - 1) * (1 + lam) = 0 := by linear_combination -hsq
  rcases mul_eq_zero.1 h with h | h
  · omega
  · linarith

/-- Prop. onezero (b): an SDS `(v, v − 1, λ)` with `v ≥ 2` and `n = v − 1 − λ ≡ 3 (mod 4)` has
`v` odd and `λ = −1`, and its translate `D'` with `D'(0) = 0` is skew: `D'(−x) = −D'(x)`. -/
theorem IsSDS.skew_of_oneZero (hD : IsSDS (Fintype.card G - 1) lam D) (hv : 2 ≤ Fintype.card G)
    (h4 : ((Fintype.card G : ℤ) - 1 - lam) % 4 = 3) :
    Odd (Fintype.card G) ∧ lam = -1 ∧ ∀ z, D z = 0 → ∀ x, D (-x + z) = -D (x + z) := by
  have hnorm (z : G) (hz : D z = 0) :
      (∀ x, (D (-x + z) : ℤ) = -(D (x + z) : ℤ)) ∧ Odd (Fintype.card G) ∧ lam = -1 :=
    skew_of_zero (D := fun x => D (x + z)) (hD.translate z) (by simp [hz]) hv h4
  obtain ⟨z, hz⟩ := exists_zero hD (by omega)
  obtain ⟨-, hodd, hlam⟩ := hnorm z hz
  refine ⟨hodd, hlam, fun z hz x => ?_⟩
  have h := (hnorm z hz).1 x
  revert h
  cases D (-x + z) <;> cases D (x + z) <;> simp

end SignedDifferenceSets.General
