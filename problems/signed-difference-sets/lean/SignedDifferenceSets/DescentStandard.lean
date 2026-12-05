module

public import SignedDifferenceSets.DividedDescent

/-!
# Descent in McFarland's standard form

McFarland: if the contraction of an SDS to `H ≠ 0` is `a = b H + m E` with `E` signed
(`{0, ±1}`-valued) and `m ≠ 0`, then `m² ∣ n`, `m² ∣ λc + |H| b² − 2 b s` and `E` is an SDS on
`H` with parameters `(|H|, n / m² + λ', λ')`, `m² λ' = λc + |H| b² − 2 b s`
(`IsSDS.isSDS_of_contract_eq`). With Turyn's congruence this is Corollary `thm:descent` with
`k'`, `λ'` derived instead of assumed (`IsSDS.isSDS_divided`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace DividedDescent

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- McFarland's descent for an SDS: a contraction `a = b H + m E` to `H ≠ 0`, `E` signed and
`m ≠ 0`, gives `n = m² n₁`, `λc + |H| b² − 2 b s = m² λ'` and `E` an SDS
`(|H|, n₁ + λ', λ')`. -/
theorem IsSDS.isSDS_of_contract_eq [DecidableEq H] (hD : IsSDS k lam D) (φ : G →+ H)
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H)
    (hH1 : ∃ g : H, g ≠ 0) {E : H → SignType} {b m : ℤ} (hm : m ≠ 0)
    (hE : ∀ x, contract φ D x = b + m * E x) :
    ∃ n₁ lam' : ℤ, (k : ℤ) - lam = m ^ 2 * n₁ ∧
      lam * c + Fintype.card H * b ^ 2 - 2 * b * ∑ x, (D x : ℤ) = m ^ 2 * lam' ∧
      ∃ k' : ℕ, (k' : ℤ) = n₁ + lam' ∧ IsSDS k' lam' E := by
  obtain ⟨g₁, hg₁⟩ := hH1
  have hA (g : H) : (if g = 0 then (k : ℤ) - lam else 0) + lam * c =
      Fintype.card H * b ^ 2 + 2 * b * (m * ∑ h, (E h : ℤ)) +
        m ^ 2 * ∑ h, (E h : ℤ) * E (h + g) := by
    rw [← IsSDS.contract_autocorr_ite hD φ hφ hcard g]
    simp only [hE]
    exact autocorr_affine (fun x => (E x : ℤ)) b m g
  have hS : m * ∑ h, (E h : ℤ) = ∑ x, (D x : ℤ) - Fintype.card H * b := by
    rw [← sum_contract φ D, Finset.mul_sum]
    simp only [hE, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h1 := hA g₁
  rw [ite_eq_right hg₁, hS] at h1
  have h0 := hA 0
  rw [ite_eq_left (rfl : (0 : H) = 0), hS] at h0
  simp only [add_zero] at h0
  set lam' := ∑ h, (E h : ℤ) * E (h + g₁) with hlam'
  set A0 := ∑ h, (E h : ℤ) * E h with hA0
  have hA0nn : 0 ≤ A0 := Finset.sum_nonneg fun h _ => mul_self_nonneg _
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  refine ⟨A0 - lam', lam', by linear_combination h0 - h1, by linear_combination h1,
    A0.toNat, by rw [Int.toNat_of_nonneg hA0nn]; ring, ?_⟩
  have hAg : ∀ g, ∑ h, (E h : ℤ) * E (h + g) = (if g = 0 then A0 - lam' else 0) + lam' := by
    intro g
    by_cases hg : g = 0
    · subst hg
      simp [hA0]
    · rw [ite_eq_right hg, zero_add]
      have h2 := hA g
      rw [ite_eq_right hg, hS] at h2
      exact mul_left_cancel₀ hm2 (by linear_combination h1 - h2)
  have h3 : ∀ x, (E x : ℤ) = 0 ∨ (E x : ℤ) = 1 ∨ (E x : ℤ) = -1 := fun x => by
    rcases E x with _ | _ | _ <;> simp
  have hsign : (fun x => SignType.sign ((E x : ℤ))) = E := funext fun x => by
    rcases E x with _ | _ | _ <;> simp
  have := isSDS_sign h3 hAg (k := A0.toNat) (by rw [Int.toNat_of_nonneg hA0nn]; ring)
  rwa [hsign] at this

/-- Corollary `thm:descent` in McFarland's standard form: under Turyn's hypotheses with
`m = q^j`, `n = m² n₁`, `m ∣ s − |H| b` and every `|y| ≤ c` with `m ∣ y − b` within `m` of
`b`, the contraction is `a = b H + m E` with `E` signed, `m²` divides `λc + |H| b² − 2 b s`
(quotient `λ'`), and `E` is an SDS `(|H|, n₁ + λ', λ')`. -/
theorem IsSDS.isSDS_divided [DecidableEq H] (hD : IsSDS k lam D) (φ : G →+ H)
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H)
    {q i j : ℕ} [Fact q.Prime]
    (hi : 0 < i) (hc : ∀ h : H, q ^ i • h = -h) (hH : (Fintype.card H : ZMod q) ≠ 0)
    (hH1 : ∃ g : H, g ≠ 0) {n₁ : ℤ} (hn : (k : ℤ) - lam = ((q : ℤ) ^ j) ^ 2 * n₁) {s b : ℤ}
    (hs : ∑ x, (D x : ℤ) = s) (hsb : (q : ℤ) ^ j ∣ s - Fintype.card H * b)
    (hbox : ∀ y : ℤ, |y| ≤ c → (q : ℤ) ^ j ∣ y - b → |y - b| ≤ (q : ℤ) ^ j) :
    ∃ E : H → SignType, (∀ x, contract φ D x = b + (q : ℤ) ^ j * E x) ∧
      ∃ lam' : ℤ, lam * c + Fintype.card H * b ^ 2 - 2 * b * s = ((q : ℤ) ^ j) ^ 2 * lam' ∧
        ∃ k' : ℕ, (k' : ℤ) = n₁ + lam' ∧ IsSDS k' lam' E := by
  have hq : (0 : ℤ) < (q : ℤ) ^ j := pow_pos (by exact_mod_cast (Fact.out : q.Prime).pos) j
  have hdvd := IsSDS.contract_dvd_sub hD φ hφ hcard hi hc hH hH1 ⟨n₁, hn⟩ (hs ▸ hsb)
  set E : H → SignType := fun x => SignType.sign ((contract φ D x - b) / (q : ℤ) ^ j) with hEdef
  have hE : ∀ x, contract φ D x = b + (q : ℤ) ^ j * E x := by
    intro x
    obtain ⟨t, ht⟩ := hdvd x
    have hb := hbox _ (by
      have := abs_contract_le φ D x
      rwa [card_fibre_eq hφ hcard] at this) ⟨t, ht⟩
    rw [ht, abs_mul, abs_of_pos hq] at hb
    have ht1 : |t| ≤ 1 := by
      by_contra h
      push Not at h
      nlinarith
    have hTx : (contract φ D x - b) / (q : ℤ) ^ j = t := by
      rw [ht]
      exact Int.mul_ediv_cancel_left _ hq.ne'
    simp only [hEdef, hTx]
    rw [abs_le] at ht1
    have : t = 0 ∨ t = 1 ∨ t = -1 := by omega
    rcases this with h | h | h <;> subst h <;> simp <;> linarith
  obtain ⟨n₁', lam', hn', hl', k', hk', hE'⟩ :=
    IsSDS.isSDS_of_contract_eq hD φ hφ hcard hH1 hq.ne' hE
  have : n₁' = n₁ := mul_left_cancel₀ (pow_ne_zero 2 hq.ne') (hn'.symm.trans hn)
  subst this
  exact ⟨E, hE, lam', hs ▸ hl', k', hk', hE'⟩

/-- `thm:descent` without `k'`, `λ'` among the hypotheses: some SDS `(|H|, n₁ + λ', λ')` with
`m² λ' = λc + |H| b² − 2 b s`. -/
theorem IsSDS.exists_hasSDS_divided (hD : IsSDS k lam D) (φ : G →+ H)
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H)
    {q i j : ℕ} [Fact q.Prime] (hi : 0 < i) (hc : ∀ h : H, q ^ i • h = -h)
    (hH : (Fintype.card H : ZMod q) ≠ 0) (hH1 : ∃ g : H, g ≠ 0) {n₁ : ℤ}
    (hn : (k : ℤ) - lam = ((q : ℤ) ^ j) ^ 2 * n₁) {s b : ℤ} (hs : ∑ x, (D x : ℤ) = s)
    (hsb : (q : ℤ) ^ j ∣ s - Fintype.card H * b)
    (hbox : ∀ y : ℤ, |y| ≤ c → (q : ℤ) ^ j ∣ y - b → |y - b| ≤ (q : ℤ) ^ j) :
    ∃ lam' : ℤ, lam * c + Fintype.card H * b ^ 2 - 2 * b * s = ((q : ℤ) ^ j) ^ 2 * lam' ∧
      ∃ k' : ℕ, (k' : ℤ) = n₁ + lam' ∧ HasSDS H k' lam' := by
  classical
  obtain ⟨E, -, lam', hl', k', hk', hE⟩ :=
    IsSDS.isSDS_divided hD φ hφ hcard hi hc hH hH1 hn hs hsb hbox
  exact ⟨lam', hl', k', hk', E, hE⟩

end DividedDescent

end SignedDifferenceSets
