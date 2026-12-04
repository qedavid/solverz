module

public import SignedDifferenceSets.FullWeight
public import SignedDifferenceSets.GaussChars

/-!
# P2, general form: one zero and `n = m²`, so `m ∣ v` (prop. onezero (a), R144 F4; N29069)

An SDS `(v, v − 1, λ)` with `v ≥ 2` and `n = v − 1 − λ = m² ≡ 1 (mod 4)`, translated so that its
zero sits at `0`, is symmetric (`FullWeight.e_neg`), so every nontrivial `ψ(D)` is real with
`ψ(D)² = n`, i.e. `±m`. Fourier inversion `v D(g) = Σ_ψ ψ(D) ψ(−g)` (`sum_charSum_mul`) makes
`(v D(g) − s) / m` an algebraic integer, and it is rational, so `m ∣ v D(g) − s` for every `g`:
at `g = 0` this is `m ∣ s`, at `g ≠ 0` (`D g = ±1`) it gives `m ∣ v` (`IsSDS.dvd_of_oneZero`).
Row N29069: `15 ∤ 325`, so `ZMod 5 × ZMod 65` has no SDS `(325, 324, 99)` (`n29069_not_hasSDS`).
-/

@[expose] public section

open ComplexConjugate

namespace SignedDifferenceSets.General

/-- A rational `a / m` that is an algebraic integer is an integer: `m ∣ a`. -/
theorem dvd_of_isIntegral_div {a m : ℤ} (hm : m ≠ 0) (h : IsIntegral ℤ ((a : ℂ) / m)) :
    m ∣ a := by
  have hq : IsIntegral ℤ ((a : ℚ) / m) := by
    rw [← isIntegral_algHom_iff ((Algebra.ofId ℚ ℂ).restrictScalars ℤ)
      ((Algebra.ofId ℚ ℂ).restrictScalars ℤ).toRingHom.injective]
    change IsIntegral ℤ (algebraMap ℚ ℂ ((a : ℚ) / m))
    simpa using h
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  have h2 : (y : ℚ) * m = a := (eq_div_iff (Int.cast_ne_zero.2 hm)).1 (by simpa using hy)
  exact ⟨y, by rw [mul_comm]; exact_mod_cast h2.symm⟩

variable {G : Type} [AddCommGroup G] [Fintype G] {lam : ℤ} {D : G → SignType}

/-- Fourier inversion: `Σ_ψ ψ(D) ψ(−g) = v D(g)`. -/
theorem sum_charSum_mul (D : G → SignType) (g : G) :
    ∑ ψ : AddChar G ℂ, charSum (AddMonoidHom.id G) D ψ * ψ (-g) =
      Fintype.card G * ((D g : ℤ) : ℂ) := by
  classical
  simp only [charSum, AddMonoidHom.id_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← AddChar.map_add_eq_mul, ← Finset.mul_sum, AddChar.sum_apply_eq_ite,
    add_neg_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- With its zero at `0`, `n = m² ≡ 1 (mod 4)`: `m ∣ v D(g) − s` for every `g`. -/
theorem dvd_sub_of_oneZero (hD : IsSDS (Fintype.card G - 1) lam D) (h0 : D 0 = 0)
    (hv : 2 ≤ Fintype.card G) {m : ℤ} (hm : m * m = (Fintype.card G : ℤ) - 1 - lam)
    (h4 : ((Fintype.card G : ℤ) - 1 - lam) % 4 = 1) (g : G) :
    m ∣ Fintype.card G * (D g : ℤ) - ∑ x, (D x : ℤ) := by
  classical
  have hm0 : m ≠ 0 := by rintro rfl; omega
  set cs : AddChar G ℂ → ℂ := charSum (AddMonoidHom.id G) D with hcs
  set s := ∑ x, (D x : ℤ)
  -- symmetric
  have h4' : (4 : ℤ) ∣ lam - Fintype.card G + 2 := Int.dvd_of_emod_eq_zero (by omega)
  have hsym (x : G) : (D (-x) : ℤ) = D x := by
    by_cases hx : x = 0
    · rw [hx, neg_zero]
    · rw [FullWeight.coe_eq hD h0 x, FullWeight.coe_eq hD h0 (-x), ite_eq_right hx,
        ite_eq_right (neg_ne_zero.2 hx), FullWeight.e_neg hD h0 h4' x]
  -- every nontrivial `ψ(D)` is `±m`
  have hn : ((Fintype.card G - 1 : ℕ) : ℂ) - lam = (m : ℂ) ^ 2 := by
    have hmC : ((m * m : ℤ) : ℂ) = ((Fintype.card G : ℤ) - 1 - lam : ℤ) := by rw [hm]
    push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card G)] at hmC ⊢
    linear_combination -hmC
  have hval (ψ : AddChar G ℂ) (hψ : ψ ≠ 0) : cs ψ = m ∨ cs ψ = -m := by
    have hnorm := hD.charSum_mul_conj (φ := AddMonoidHom.id G) Function.surjective_id hψ
    have hreal : conj (cs ψ) = cs ψ := by
      simp only [hcs, charSum, map_sum, map_mul, map_intCast, AddMonoidHom.id_apply,
        ← AddChar.map_neg_eq_conj]
      exact Fintype.sum_equiv (Equiv.neg G) _ _ fun x => by rw [Equiv.neg_apply, hsym]
    rw [← hcs, hreal, ← sq, hn] at hnorm
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hnorm
  have hcs0 : cs 0 = s := by simp [hcs, charSum, s]
  -- `(v D(g) − s) / m` is an algebraic integer
  have hroot (ψ : AddChar G ℂ) (a : G) : IsIntegral ℤ (ψ a) := by
    refine IsIntegral.of_pow (Fintype.card_pos (α := G)) ?_
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hcoef (ψ : AddChar G ℂ) : IsIntegral ℤ ((cs ψ - if ψ = 0 then (s : ℂ) else 0) / m) := by
    by_cases hψ : ψ = 0
    · rw [ite_eq_left hψ, hψ, hcs0, sub_self, zero_div]
      exact isIntegral_zero
    · have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm0
      rw [ite_eq_right hψ, sub_zero]
      rcases hval ψ hψ with h | h
      · rw [h, div_self hm']
        exact isIntegral_one
      · rw [h, neg_div, div_self hm']
        exact isIntegral_one.neg
  have hT : ∑ ψ : AddChar G ℂ, (cs ψ - if ψ = 0 then (s : ℂ) else 0) / m * ψ (-g) =
      ((Fintype.card G * (D g : ℤ) - s : ℤ) : ℂ) / m := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib, hcs,
      sum_charSum_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      AddChar.zero_apply, mul_one]
    push_cast
    ring
  refine dvd_of_isIntegral_div hm0 ?_
  rw [← hT]
  exact IsIntegral.sum _ fun ψ _ => (hcoef ψ).mul (hroot ψ _)

/-- Prop. onezero (a) with `m ∣ v` (R144 F4): an SDS `(v, v − 1, λ)` with `v ≥ 2` and
`n = v − 1 − λ = m² ≡ 1 (mod 4)` has `m ∣ s` and `m ∣ v`. -/
theorem IsSDS.dvd_of_oneZero (hD : IsSDS (Fintype.card G - 1) lam D) (hv : 2 ≤ Fintype.card G)
    {m : ℤ} (hm : m * m = (Fintype.card G : ℤ) - 1 - lam)
    (h4 : ((Fintype.card G : ℤ) - 1 - lam) % 4 = 1) :
    m ∣ ∑ x, (D x : ℤ) ∧ m ∣ (Fintype.card G : ℤ) := by
  classical
  obtain ⟨z, hz⟩ := FullWeight.exists_zero hD (by omega)
  set D' : G → SignType := fun x => D (x + z)
  have hT : IsSDS (Fintype.card G - 1) lam D' := hD.translate z
  have h0 : D' 0 = 0 := by simp [D', hz]
  have hs : ∑ x, (D' x : ℤ) = ∑ x, (D x : ℤ) :=
    Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ => rfl
  have hms : m ∣ ∑ x, (D x : ℤ) := by
    have h := dvd_sub_of_oneZero hT h0 hv hm h4 0
    rw [h0, SignType.coe_zero, mul_zero, zero_sub, dvd_neg, hs] at h
    exact h
  refine ⟨hms, ?_⟩
  obtain ⟨g, hg⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card G) 0
  have h1 : m ∣ Fintype.card G * (D' g : ℤ) := by
    have hms' : m ∣ ∑ x, (D' x : ℤ) := by rw [hs]; exact hms
    have h := dvd_add (dvd_sub_of_oneZero hT h0 hv hm h4 g) hms'
    rwa [sub_add_cancel] at h
  have hsq : (D' g : ℤ) * D' g = 1 := by
    rw [FullWeight.coe_eq hT h0 g, ite_eq_right hg]
    rcases FullWeight.e_mem D' g with h | h <;> rw [h] <;> norm_num
  have h2 := h1.mul_right (D' g : ℤ)
  rwa [mul_assoc, hsq, mul_one] at h2

/-- N29069: `ZMod 5 × ZMod 65` has no SDS `(325, 324, 99)`: `n = 225 = 15²`, `15 ∤ 325`. -/
theorem n29069_not_hasSDS : ¬ HasSDS (ZMod 5 × ZMod 65) 324 99 := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (ZMod 5 × ZMod 65) = 325 := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  rw [show (324 : ℕ) = Fintype.card (ZMod 5 × ZMod 65) - 1 by rw [hcard]] at hD
  have h := (IsSDS.dvd_of_oneZero hD (by rw [hcard]; norm_num) (m := 15)
    (by rw [hcard]; norm_num) (by rw [hcard]; norm_num)).2
  rw [hcard] at h
  norm_num at h

end SignedDifferenceSets.General
