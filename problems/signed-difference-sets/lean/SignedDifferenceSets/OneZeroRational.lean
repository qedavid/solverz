module

public import SignedDifferenceSets.Multiplier
public import SignedDifferenceSets.OneZero
public import SignedDifferenceSets.SelfConjugacy

/-!
# Rationality of a symmetric SDS with square `n` (R69; groundwork for N15235, N15237)

Let `a : G → ℤ` be symmetric with autocorrelation `m² [g = 0] + μ`, and `p` an odd prime with
`p ∤ v m`. In `F_p[G]` with `A = ∑ a x [x]`: `A² = m² + μ G`, so by induction
`A (A²)^j = m^(2j) A + C G`; Frobenius makes `A^p` the image of `a` under `x ↦ p x`, and
`m^(p−1) = 1`, so that image is `A + C G = A + d G`. Comparing coefficient sums gives `v d = 0`,
so `d = 0` and `a (σ⁻¹ g) ≡ a g (mod p)` (`dvd_sub_of_sq`). An SDS takes values in `{−1, 0, 1}`,
so for `p ≥ 3` it is fixed by `x ↦ p x` (`IsSDS.nsmul_eq_of_sq`): character-free, the
rationality step of R69's rows (`n = 81`, `p = 11` generates the units mod `9` and `27`).
-/

@[expose] public section

open AddMonoidAlgebra

namespace SignedDifferenceSets

namespace OneZero

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Frobenius in `F_p[G]`: `A^p` is `A`'s image under `x ↦ p x`. -/
theorem ofFun_pow_char {p : ℕ} [Fact p.Prime] (σ : G ≃+ G) (hσ : ∀ x, σ x = p • x)
    (b : G → ZMod p) : ofFun b ^ p = ofFun (fun x => b (σ.symm x)) := by
  have h := toAlg_pow b 1
  rw [pow_one] at h
  change toAlg b ^ p = _
  rw [h, ofFun]
  simp only [← hσ]
  exact Fintype.sum_equiv σ.toEquiv _ _ fun x => by simp

/-- `a (σ⁻¹ g) ≡ a g (mod p)` for a symmetric `a` with autocorrelation `m² [g = 0] + μ`. -/
theorem dvd_sub_of_sq [DecidableEq G] {a : G → ℤ} {m μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then m * m else 0) + μ)
    (hsym : ∀ x, a (-x) = a x) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpv : ¬ (p : ℤ) ∣ Fintype.card G) (hpm : ¬ (p : ℤ) ∣ m) (σ : G ≃+ G)
    (hσ : ∀ x, σ x = p • x) (g : G) : (p : ℤ) ∣ a (σ.symm g) - a g := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ofFun (fun x => (a x : ZMod p)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = univSum (ZMod p) G := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, ∑ x, a x = s := ⟨_, rfl⟩
  have hXX := ofFun_mul_ofFun_neg_of_autocorr (R := ZMod p) ha
  have hneg : ofFun (fun x => (a (-x) : ZMod p)) = ofFun (fun x => (a x : ZMod p)) := by
    simp only [hsym]
  rw [hneg, ← hA, ← hU] at hXX
  have hAU : A * U = (s : (ZMod p)[G]) * U := by
    rw [hA, hU]
    exact ofFun_intCast_mul_univSum a hs
  have hUU : U * U = (Fintype.card G : (ZMod p)[G]) * U := by
    have h := ofFun_intCast_mul_univSum (R := ZMod p) (fun _ : G => (1 : ℤ))
      (s := Fintype.card G) (by simp)
    simp only [Int.cast_one, Int.cast_natCast] at h
    rw [hU]
    exact h
  push_cast at hXX hAU
  -- `A (A²)^j = m^(2j) A + C G`
  have key : ∀ j : ℕ, ∃ C : (ZMod p)[G],
      A * (A * A) ^ j = ((m : (ZMod p)[G]) * m) ^ j * A + C * U := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨((m : (ZMod p)[G]) * m) ^ j * μ * s + C * (m * m) +
        C * μ * (Fintype.card G : (ZMod p)[G]), ?_⟩
      rw [pow_succ, ← mul_assoc, hC, hXX]
      linear_combination (((m : (ZMod p)[G]) * m) ^ j * μ) * hAU + (C * μ) * hUU
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  obtain ⟨C, hC⟩ := key k
  -- `m^(p − 1) = 1`
  have hm1 : ((m : (ZMod p)[G]) * m) ^ k = 1 := by
    have hmz : (m : ZMod p) ≠ 0 := fun h => hpm ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 h)
    have h1 : (m : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hmz
    have hdvd : (p : ℤ) ∣ (m * m) ^ k - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← sq, ← pow_mul, show 2 * k = p - 1 by omega, h1, sub_self]
    have := (CharP.intCast_eq_zero_iff ((ZMod p)[G]) p _).2 hdvd
    push_cast at this
    linear_combination this
  -- the image of `a` is `A + C G`
  have hpow := ofFun_pow_char σ hσ (fun y => ((a y : ℤ) : ZMod p))
  rw [← hA] at hpow
  have hp' : A ^ p = A ^ (2 * k + 1) := congrArg (A ^ ·) hk
  have hY : ofFun (fun x => ((a (σ.symm x) : ℤ) : ZMod p)) = A + C * U := by
    rw [← hpow, hp', pow_succ, pow_mul, sq, mul_comm, hC, hm1, one_mul]
  have hCof : C = ofFun (fun x => C.coeff x) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
    rw [coeff_ofFun]
  rw [hCof, hU, ofFun_mul_univSum] at hY
  -- coefficientwise, and the coefficient sums
  have hco (y : G) : ((a (σ.symm y) : ℤ) : ZMod p) = (a y : ZMod p) + ∑ x, C.coeff x := by
    have h := congrArg (fun z => z.coeff y) hY
    simp only [coeff_add, Finsupp.add_apply, coeff_ofFun] at h
    rw [h, hA, coeff_ofFun]
  have hsum : ∑ y, ((a (σ.symm y) : ℤ) : ZMod p) = ∑ y, (a y : ZMod p) :=
    Fintype.sum_equiv σ.symm.toEquiv _ _ fun y => rfl
  simp only [hco, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    add_eq_left] at hsum
  have hv : ((Fintype.card G : ℕ) : ZMod p) ≠ 0 := by
    intro h
    apply hpv
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  have hd : ∑ x, C.coeff x = 0 := (mul_eq_zero.1 hsum).resolve_left hv
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hco, hd, add_zero, sub_self]

variable {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- A symmetric SDS with `n = m²` is fixed by `x ↦ p x` for an odd prime `p ∤ v m`. -/
theorem _root_.SignedDifferenceSets.IsSDS.nsmul_eq_of_sq (hD : IsSDS k lam D)
    (hsym : ∀ x, D (-x) = D x) {m : ℤ} (hn : (k : ℤ) - lam = m * m) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpv : ¬ (p : ℤ) ∣ Fintype.card G) (hpm : ¬ (p : ℤ) ∣ m) (x : G) :
    D (p • x) = D x := by
  classical
  have hpv' : ¬ p ∣ Fintype.card G := fun h => hpv (Int.natCast_dvd_natCast.2 h)
  have hcop : IsCoprime (p : ℤ) (Fintype.card G : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpv')
  have hinj : Function.Injective fun x : G => p • x := by
    simpa only [natCast_zsmul] using zsmul_injective_of_isCoprime (G := G) (z := p) hcop
  let σ : G ≃+ G := AddEquiv.ofBijective (AddMonoidHom.mk' (fun x : G => p • x) (smul_add p))
    (Finite.injective_iff_bijective.1 hinj)
  have hσ (y : G) : σ y = p • y := rfl
  have ha : ∀ g, ∑ h, (D h : ℤ) * (D (h + g) : ℤ) = (if g = 0 then m * m else 0) + lam := by
    intro g
    rw [hD.autocorr g, hn]
  have hdvd := dvd_sub_of_sq ha (fun y => by rw [hsym]) hp hp2 hpv hpm σ hσ (σ x)
  rw [AddEquiv.symm_apply_apply] at hdvd
  have h3 : 3 ≤ p := by
    rcases hp.two_le.lt_or_eq with h | h
    · omega
    · exact absurd h.symm hp2
  have key : ∀ u w : SignType, (p : ℤ) ∣ (u : ℤ) - w → u = w := by
    intro u w h
    by_contra hne
    have hnz : (u : ℤ) - w ≠ 0 := fun h0 => hne (sign_eq_of_cast_eq (by linarith))
    have hle : p ≤ ((u : ℤ) - w).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hnz) (by simpa using Int.natAbs_dvd_natAbs.2 h)
    have h2 : ((u : ℤ) - w).natAbs ≤ 2 := by
      cases u <;> cases w <;> decide
    omega
  rw [← hσ x]
  exact (key _ _ hdvd).symm

end OneZero

end SignedDifferenceSets
