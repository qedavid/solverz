module

public import SignedDifferenceSets.InertiaDescent
public import SignedDifferenceSets.Moments
public import SignedDifferenceSets.Iso

/-!
# Descent D: the divided coset sums (R90)

On a quotient `H` of order prime to `q`, `q` self-conjugate on `H` and `q^(2j) ∣ n`, C5 makes
the coset sums `F` agree mod `m = q^j`: `F = b + m T`, and `T` has autocorrelation
`(n / m²) [g = 0] + μ'` with `m² μ' = λc + |H| b² − 2 b s` (`autocorr_div`). When `T` takes
values in `{0, ±1}` it is an SDS on `H` (D-sds, `IsSDS.hasSDS_divided`); with any values C56
applies to `T` (`not_hasSDS_of_inertiaDescRow`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace DividedDescent

section Int

variable {H : Type*} [AddCommGroup H] [Fintype H]

/-- The autocorrelation of `b + m T`. -/
theorem autocorr_affine (T : H → ℤ) (b m : ℤ) (g : H) :
    ∑ h, (b + m * T h) * (b + m * T (h + g)) =
      Fintype.card H * b ^ 2 + 2 * b * (m * ∑ h, T h) + m ^ 2 * ∑ h, T h * T (h + g) := by
  have hshift : ∑ h, T (h + g) = ∑ h, T h :=
    Fintype.sum_equiv (Equiv.addRight g) _ _ (fun _ => rfl)
  have e : ∀ h, (b + m * T h) * (b + m * T (h + g)) =
      b ^ 2 + b * m * T (h + g) + b * m * T h + m ^ 2 * (T h * T (h + g)) := fun h => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hshift, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

variable [DecidableEq H]

/-- D: `F` with autocorrelation `n [g = 0] + μ`, `m ∣ F − b` everywhere, `n = m² n₁`: the
divided `T = (F − b) / m` has autocorrelation `n₁ [g = 0] + μ'` (`μ'` its value at any
`g₁ ≠ 0`), and `m² μ' = μ + |H| b² − 2 b Σ F`. -/
theorem autocorr_div {F : H → ℤ} {n μ b m n₁ : ℤ}
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then n else 0) + μ) (hm : m ≠ 0)
    (hdvd : ∀ x, m ∣ F x - b) (hn : n = m ^ 2 * n₁) {g₁ : H} (hg₁ : g₁ ≠ 0) :
    (∀ g, ∑ h, (F h - b) / m * ((F (h + g) - b) / m) =
      (if g = 0 then n₁ else 0) + ∑ h, (F h - b) / m * ((F (h + g₁) - b) / m)) ∧
    m ^ 2 * ∑ h, (F h - b) / m * ((F (h + g₁) - b) / m) =
      μ + Fintype.card H * b ^ 2 - 2 * b * ∑ h, F h := by
  set T : H → ℤ := fun x => (F x - b) / m with hTdef
  have hT : ∀ x, b + m * T x = F x := fun x => by
    simp only [hTdef]
    rw [Int.mul_ediv_cancel' (hdvd x)]
    ring
  have hS : m * ∑ h, T h = ∑ h, F h - Fintype.card H * b := by
    rw [Finset.mul_sum]
    simp only [← hT, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have e (g : H) := autocorr_affine T b m g
  simp only [hT] at e
  have e1 := e g₁
  rw [hF g₁, ite_eq_right hg₁, zero_add] at e1
  refine ⟨fun g => ?_, ?_⟩
  · have e2 := e g
    rw [hF g] at e2
    refine mul_left_cancel₀ (pow_ne_zero 2 hm) ?_
    split_ifs at e2 ⊢ with hg
    · rw [hn] at e2
      linear_combination e1 - e2
    · linear_combination e1 - e2
  · rw [hS] at e1
    linear_combination -e1

/-- A `{0, ±1}`-valued `T` with autocorrelation `n₁ [g = 0] + μ` is an SDS. -/
theorem isSDS_sign {T : H → ℤ} (h3 : ∀ x, T x = 0 ∨ T x = 1 ∨ T x = -1) {n₁ μ : ℤ}
    (hA : ∀ g, ∑ h, T h * T (h + g) = (if g = 0 then n₁ else 0) + μ) {k : ℕ}
    (hk : (k : ℤ) = n₁ + μ) : IsSDS k μ (fun x => SignType.sign (T x)) := by
  have hc : ∀ x, ((SignType.sign (T x) : SignType) : ℤ) = T x := fun x => by
    rcases h3 x with h | h | h <;> simp [h]
  refine ⟨?_, fun g hg => ?_⟩
  · have h0 := hA 0
    simp only [add_zero, ite_true] at h0
    have hcard : (((Finset.univ.filter fun x => SignType.sign (T x) ≠ 0).card : ℕ) : ℤ) =
        ∑ x, T x * T x := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rcases h3 x with h | h | h <;> simp [h]
    exact_mod_cast hcard.trans (h0.trans hk.symm)
  · simp only [hc]
    rw [hA g, ite_eq_right hg, zero_add]

end Int

section SDS

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- The coset sums' autocorrelation: `n [g = 0] + λc`. -/
theorem IsSDS.contract_autocorr_ite (hD : IsSDS k lam D) (φ : G →+ H)
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H) (g : H) :
    ∑ h, contract φ D h * contract φ D (h + g) =
      (if g = 0 then (k : ℤ) - lam else 0) + lam * c := by
  by_cases hg : g = 0
  · subst hg
    simp only [add_zero, ite_true]
    rw [hD.contract_sq φ, card_fibre_eq hφ hcard, Nat.cast_sub (one_le_of_card hcard),
      Nat.cast_one]
    ring
  · rw [hD.contract_autocorr φ g hg, card_fibre_eq hφ hcard, ite_eq_right hg, zero_add]

/-- The coset sums add up to `Σ D`. -/
theorem sum_contract (φ : G →+ H) (D : G → SignType) :
    ∑ h, contract φ D h = ∑ x, (D x : ℤ) :=
  sum_fibre φ fun x => (D x : ℤ)

/-- C5 with the residue read off the sign sum: `q^j ∣ F x − b` when `q^j ∣ s − |H| b`. -/
theorem IsSDS.contract_dvd_sub (hD : IsSDS k lam D) (φ : G →+ H) (hφ : Function.Surjective φ)
    {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H) {q i j : ℕ} [hq : Fact q.Prime]
    (hi : 0 < i) (hc : ∀ h : H, q ^ i • h = -h) (hH : (Fintype.card H : ZMod q) ≠ 0)
    (hH1 : ∃ g : H, g ≠ 0) (hn : ((q : ℤ) ^ j) ^ 2 ∣ k - lam) {b : ℤ}
    (hsb : (q : ℤ) ^ j ∣ ∑ x, (D x : ℤ) - Fintype.card H * b) (x : H) :
    (q : ℤ) ^ j ∣ contract φ D x - b := by
  have hn' : (q : ℤ) ^ (2 * j) ∣ k - lam := by rwa [mul_comm, pow_mul]
  have hcon (y : H) : (q : ℤ) ^ j ∣ contract φ D y - contract φ D 0 :=
    (hD.contract_congr_pow φ hφ hcard hi hc hH hH1 hn' 0 y).dvd
  have hsum : (q : ℤ) ^ j ∣ ∑ x, (D x : ℤ) - Fintype.card H * contract φ D 0 := by
    rw [← sum_contract φ D]
    have : ∑ h, contract φ D h - Fintype.card H * contract φ D 0 =
        ∑ h, (contract φ D h - contract φ D 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [this]
    exact Finset.dvd_sum fun y _ => hcon y
  have hcop : IsCoprime ((q : ℤ) ^ j) (Fintype.card H : ℤ) := by
    have h1 : Nat.Coprime q (Fintype.card H) :=
      (Nat.Prime.coprime_iff_not_dvd hq.out).2 fun h =>
        hH ((CharP.cast_eq_zero_iff (ZMod q) q _).2 h)
    have := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left j h1)
    simpa using this
  have h0 : (q : ℤ) ^ j ∣ Fintype.card H * (contract φ D 0 - b) := by
    have := dvd_sub hsb hsum
    rw [show ∑ x, (D x : ℤ) - Fintype.card H * b - (∑ x, (D x : ℤ) -
      Fintype.card H * contract φ D 0) = Fintype.card H * (contract φ D 0 - b) by ring] at this
    exact this
  have h0' := hcop.dvd_of_dvd_mul_left h0
  have := dvd_add (hcon x) h0'
  rwa [show contract φ D x - contract φ D 0 + (contract φ D 0 - b) = contract φ D x - b by ring]
    at this

omit [DecidableEq H] in
/-- D-sds: under C5's hypotheses with `m = q^j`, `n = m² n₁`, `m ∣ s − |H| b` and every
`|y| ≤ c` with `m ∣ y − b` within `m` of `b`, the divided coset sums are an SDS
`(|H|, k', λ')` with `k' = n₁ + λ'`, `m² λ' = λc + |H| b² − 2 b s`. -/
theorem IsSDS.hasSDS_divided (hD : IsSDS k lam D) (φ : G →+ H) (hφ : Function.Surjective φ)
    {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H) {q i j : ℕ} [Fact q.Prime]
    (hi : 0 < i) (hc : ∀ h : H, q ^ i • h = -h) (hH : (Fintype.card H : ZMod q) ≠ 0)
    (hH1 : ∃ g : H, g ≠ 0) {n₁ : ℤ} (hn : (k : ℤ) - lam = ((q : ℤ) ^ j) ^ 2 * n₁) {s b : ℤ}
    (hs : ∑ x, (D x : ℤ) = s) (hsb : (q : ℤ) ^ j ∣ s - Fintype.card H * b)
    (hbox : ∀ y : ℤ, |y| ≤ c → (q : ℤ) ^ j ∣ y - b → |y - b| ≤ (q : ℤ) ^ j) {k' : ℕ}
    {lam' : ℤ} (hk' : (k' : ℤ) = n₁ + lam')
    (hl' : ((q : ℤ) ^ j) ^ 2 * lam' = lam * c + Fintype.card H * b ^ 2 - 2 * b * s) :
    HasSDS H k' lam' := by
  classical
  have hq : (0 : ℤ) < (q : ℤ) ^ j := pow_pos (by exact_mod_cast (Fact.out : q.Prime).pos) j
  have hdvd := IsSDS.contract_dvd_sub hD φ hφ hcard hi hc hH hH1 ⟨n₁, hn⟩ (hs ▸ hsb)
  obtain ⟨g₁, hg₁⟩ := hH1
  obtain ⟨hA, hμ⟩ := autocorr_div (IsSDS.contract_autocorr_ite hD φ hφ hcard) hq.ne' hdvd hn hg₁
  set T : H → ℤ := fun x => (contract φ D x - b) / (q : ℤ) ^ j with hTdef
  have h3 : ∀ x, T x = 0 ∨ T x = 1 ∨ T x = -1 := fun x => by
    obtain ⟨t, ht⟩ := hdvd x
    have hb := hbox _ (by
      have := abs_contract_le φ D x
      rwa [card_fibre_eq hφ hcard] at this) ⟨t, ht⟩
    have hTx : T x = t := by
      simp only [hTdef, ht]
      exact Int.mul_ediv_cancel_left _ hq.ne'
    rw [hTx]
    rw [ht, abs_mul, abs_of_pos hq] at hb
    have : |t| ≤ 1 := by
      by_contra h
      push Not at h
      nlinarith
    rw [abs_le] at this
    omega
  rw [sum_contract, hs, ← hl'] at hμ
  have hμ' := mul_left_cancel₀ (pow_ne_zero 2 hq.ne') hμ
  rw [hμ'] at hA
  exact ⟨_, isSDS_sign h3 hA hk'⟩

omit [DecidableEq H] in
/-- D-sds for both signs of `s`: `s₀² = k + λ(v − 1)`, the certificate `b` serving `s₀` and
`−b` serving `−s₀`. -/
theorem IsSDS.hasSDS_divided_pm (hD : IsSDS k lam D) (φ : G →+ H)
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * Fintype.card H)
    {q i j : ℕ} [Fact q.Prime] (hi : 0 < i) (hc : ∀ h : H, q ^ i • h = -h)
    (hH : (Fintype.card H : ZMod q) ≠ 0) (hH1 : ∃ g : H, g ≠ 0) {n₁ : ℤ}
    (hn : (k : ℤ) - lam = ((q : ℤ) ^ j) ^ 2 * n₁) {s₀ b : ℤ}
    (hs₀ : s₀ ^ 2 = k + lam * ((c : ℤ) * Fintype.card H - 1))
    (hsb : (q : ℤ) ^ j ∣ s₀ - Fintype.card H * b)
    (hbox : ∀ y : ℤ, |y| ≤ c → (q : ℤ) ^ j ∣ y - b → |y - b| ≤ (q : ℤ) ^ j) {k' : ℕ}
    {lam' : ℤ} (hk' : (k' : ℤ) = n₁ + lam')
    (hl' : ((q : ℤ) ^ j) ^ 2 * lam' = lam * c + Fintype.card H * b ^ 2 - 2 * b * s₀) :
    HasSDS H k' lam' := by
  classical
  have hsq := hD.sum_contract_sq φ hφ hcard
  rw [sum_contract, ← hs₀] at hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hs | hs
  · exact IsSDS.hasSDS_divided hD φ hφ hcard hi hc hH hH1 hn hs (hs ▸ hsb) hbox hk' hl'
  · refine IsSDS.hasSDS_divided hD φ hφ hcard hi hc hH hH1 hn (b := -b) hs ?_ (fun y hy hyb => ?_)
      hk' (by rw [hl']; ring)
    · have := dvd_neg.2 hsb
      rwa [show -(s₀ - Fintype.card H * b) = -s₀ - Fintype.card H * -b by ring] at this
    · have h := hbox (-y) (by rwa [abs_neg]) (by
        have := dvd_neg.2 hyb
        rwa [show -(y - -b) = -y - b by ring] at this)
      rwa [show -y - b = -(y - -b) by ring, abs_neg] at h

end SDS

/-! ### Rows -/

/-- A D-sds row: `Grp ms` onto `Grp ms'` (forms `A`, preimages `P`, fibres `c`), `q` prime,
`q^i ≡ −1` on every factor of `ms'`, `q ∤ |H| > 1`, `m = q^j`, `n = m² n₁`, `s₀² = k + λ(v − 1)`,
`m ∣ s₀ − |H| b`, the box, `k' = n₁ + λ'`, `m² λ' = λc + |H| b² − 2 b s₀`. -/
def DescRow (ms ms' : List ℕ) (A P : List (List ℕ)) (c k : ℕ) (lam : ℤ) (q i j : ℕ)
    (n₁ s₀ b : ℤ) (k' : ℕ) (lam' : ℤ) : Prop :=
  MapOk ms ms' A ∧ SurjCert ms ms' A P ∧ ms.prod = c * ms'.prod ∧ IsPrimeTD q ∧ 0 < i ∧
    (∀ d ∈ ms', (q ^ i + 1) % d = 0) ∧ ms'.prod % q ≠ 0 ∧ 1 < ms'.prod ∧
    (k : ℤ) - lam = ((q : ℤ) ^ j) ^ 2 * n₁ ∧ s₀ ^ 2 = k + lam * ((ms.prod : ℤ) - 1) ∧
    (s₀ - ms'.prod * b) % (q : ℤ) ^ j = 0 ∧
    (∀ y ∈ List.range (2 * c + 1), ((y : ℤ) - c - b) % (q : ℤ) ^ j = 0 →
      |(y : ℤ) - c - b| ≤ (q : ℤ) ^ j) ∧
    (k' : ℤ) = n₁ + lam' ∧ ((q : ℤ) ^ j) ^ 2 * lam' = lam * c + ms'.prod * b ^ 2 - 2 * b * s₀

instance (ms ms' : List ℕ) (A P : List (List ℕ)) (c k : ℕ) (lam : ℤ) (q i j : ℕ)
    (n₁ s₀ b : ℤ) (k' : ℕ) (lam' : ℤ) :
    Decidable (DescRow ms ms' A P c k lam q i j n₁ s₀ b k' lam') := by
  unfold DescRow; infer_instance

/-- A D-sds row whose divided row `(|H|, k', λ')` has no SDS on `Grp ms'` has none. -/
theorem not_hasSDS_of_descRow {ms ms' : List ℕ} {A P : List (List ℕ)} {c k : ℕ} {lam : ℤ}
    {q i j : ℕ} {n₁ s₀ b : ℤ} {k' : ℕ} {lam' : ℤ}
    (h : DescRow ms ms' A P c k lam q i j n₁ s₀ b k' lam') (inst' : Fintype (Grp ms'))
    (hred : ¬ @HasSDS (Grp ms') _ inst' k' lam') (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hmap, hsurj, hprod, hqT, hi, hdiv, hqH, hH1, hn, hs₀, hsb, hbox, hk', hl'⟩ := h
  have : Fact q.Prime := ⟨hqT.prime⟩
  have hφ : Function.Surjective (linMap ms ms' A hmap) := linMap_surjective hmap hsurj
  have hcardH : Fintype.card (Grp ms') = ms'.prod := Grp.card_eq ms'
  have hcard : Fintype.card (Grp ms) = c * Fintype.card (Grp ms') := by
    rw [Grp.card_eq, hcardH, hprod]
  have hc (x : Grp ms') : q ^ i • x = -x := by
    have := Grp.nsmul_eq_zero (N := q ^ i + 1) ms'
      (fun d hd => Nat.dvd_of_mod_eq_zero (hdiv d hd)) x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hH : (Fintype.card (Grp ms') : ZMod q) ≠ 0 := by
    rw [hcardH]
    intro h0
    exact hqH (Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff (ZMod q) q _).1 h0))
  refine hred (IsSDS.hasSDS_divided_pm hD (linMap ms ms' A hmap) hφ hcard hi hc hH
    (Grp.exists_ne_zero ms' hH1) hn (s₀ := s₀) (b := b) ?_ ?_ (fun y hy hyb => ?_) hk' ?_)
  · rw [hcardH, hs₀, hprod]
    push_cast
    ring
  · rw [hcardH]
    exact Int.dvd_of_emod_eq_zero hsb
  · have hy' := abs_le.1 hy
    have hmem : (y + c).toNat ∈ List.range (2 * c + 1) :=
      List.mem_range.2 (by omega)
    have e : (((y + c).toNat : ℕ) : ℤ) - c = y := by omega
    have := hbox _ hmem
    rw [e] at this
    exact this (Int.emod_eq_zero_of_dvd hyb)
  · rw [hcardH, hl']

/-- C56 ∘ D: a row contracting onto `ZMod M`, `M = p e` (`p ≠ e` odd primes), with
`n = p q^(2j)`, `q` prime, `q^i ≡ −1 (mod M)`, `q ∤ M`, and `InertiaRow`'s `t`, `w`. -/
def InertiaDescRow (ms A P : List ℕ) (M c k : ℕ) (lam : ℤ) (p e t w q i j : ℕ) : Prop :=
  MapOk ms [M] [A] ∧ SurjCert ms [M] [A] [P] ∧ ms.prod = c * M ∧ M = p * e ∧ IsPrimeTD p ∧
    IsPrimeTD e ∧ p ≠ 2 ∧ e ≠ 2 ∧ p ≠ e ∧ IsPrimeTD q ∧ 0 < i ∧ (q ^ i + 1) % M = 0 ∧
    M % q ≠ 0 ∧ (k : ℤ) - lam = p * ((q : ℤ) ^ j) ^ 2 ∧ t % e = 1 ∧ t ^ (p - 1) % M = 1 ∧
    (t - 1) * w % p = 1 ∧ ∀ a ∈ List.range p, a ≠ 0 → ∃ i ∈ List.range p, (t % p) ^ i % p = a

instance (ms A P : List ℕ) (M c k : ℕ) (lam : ℤ) (p e t w q i j : ℕ) :
    Decidable (InertiaDescRow ms A P M c k lam p e t w q i j) := by
  unfold InertiaDescRow; infer_instance

/-- A row meeting `InertiaDescRow` has no SDS: the divided coset sums on `ZMod M` have
autocorrelation `p [g = 0] + μ'`, which `false_of_inertia` excludes. -/
theorem not_hasSDS_of_inertiaDescRow {ms A P : List ℕ} {M c k : ℕ} {lam : ℤ}
    {p e t w q i j : ℕ} (h : InertiaDescRow ms A P M c k lam p e t w q i j)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hmap, hsurj, hprod, hM, hpT, heT, hp2, he2, hpe, hqT, hi, hqM, hqM', hn, hte, htm, htw,
    hgen⟩ := h
  have hp := hpT.prime
  have he := heT.prime
  have : Fact q.Prime := ⟨hqT.prime⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hM0 : 0 < M := by rw [hM]; exact Nat.mul_pos hp.pos he.pos
  have : NeZero M := ⟨hM0.ne'⟩
  have hM1 : 1 < M := by rw [hM]; nlinarith [hp.two_le, he.two_le]
  let φ : Grp ms →+ ZMod M := linMap ms [M] [A] hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcard : Fintype.card (Grp ms) = c * Fintype.card (ZMod M) := by
    rw [Grp.card_eq, hprod, ZMod.card]
  have hc (x : ZMod M) : q ^ i • x = -x := by
    have := zmod_nsmul_eq_zero (Nat.dvd_of_mod_eq_zero hqM) x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hH : (Fintype.card (ZMod M) : ZMod q) ≠ 0 := by
    rw [ZMod.card]
    intro h0
    exact hqM' (Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff (ZMod q) q _).1 h0))
  have hg₁ : (1 : ZMod M) ≠ 0 := zmod_one_ne_zero hM1
  have hn' : (q : ℤ) ^ (2 * j) ∣ k - lam := ⟨p, by rw [hn, mul_comm 2 j, pow_mul]; ring⟩
  have hdvd (x : ZMod M) : (q : ℤ) ^ j ∣ contract φ D x - contract φ D 0 :=
    (hD.contract_congr_pow φ hφ hcard hi hc hH ⟨1, hg₁⟩ hn' 0 x).dvd
  have hq : (0 : ℤ) < (q : ℤ) ^ j := pow_pos (by exact_mod_cast (Fact.out : q.Prime).pos) j
  obtain ⟨hA, -⟩ := autocorr_div (n₁ := p) (IsSDS.contract_autocorr_ite hD φ hφ hcard) hq.ne'
    hdvd (hn.trans (mul_comm _ _)) hg₁
  refine InertiaDescent.false_of_inertia hM hp he hp2 he2 hpe hA hte htm htw fun a ha => ?_
  obtain ⟨i, -, hi⟩ := hgen a.val (List.mem_range.2 (ZMod.val_lt a))
    (by rwa [Ne, ZMod.val_eq_zero])
  refine ⟨i, ?_⟩
  rw [← ZMod.natCast_mod t p, ← Nat.cast_pow, ← ZMod.natCast_mod ((t % p) ^ i) p, hi,
    ZMod.natCast_zmod_val]

end DividedDescent

end SignedDifferenceSets
