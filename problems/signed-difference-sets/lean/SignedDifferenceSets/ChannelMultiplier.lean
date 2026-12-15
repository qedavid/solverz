module

public import SignedDifferenceSets.InertiaDescent
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# The channel multiplier: Tan 2018 Thm 3.4 at channel order `p` (G1e rule T, R82 T1)

An SDS on `U × V` contracted along a line of `U = ZMod p × ZMod p` onto `ZMod (p w)` gives
`F : ZMod (p w) → ℤ` with autocorrelation `n [g = 0] + μ`; its channel
`X = ∑_j F(j, ·) ζ_p^j ∈ ℤ[ζ_p][ZMod w]` has `X X* = n`. Functions modulo `w`-periodic ones are
`ℤ[ζ_p][V]` (`p` prime). For `T ≡ 1 (mod p)` fixing every prime ideal above `n`:

* `dvd_sub_of_isIntegral`: `(∑ c_l ω^l)/n` integral ⇒ `n ∣ c_l − c_0` (`ℤ[ω]` integrally closed).
* `dvd_sub_of_channel` (step 1): Fourier inversion over `V` only gives `n ∣ W(x + w) − W(x)`,
  `W = F(T ·) ⋆ F(−·)`, from `n ∣ χ_u(W)` at the channel characters (`w u ≠ 0`).
* `exists_chi_eq_of_channel` (step 2, the trace form): `W/n` is `±[k]` modulo periodic functions
  (`exists_eq_add_ite_of_sum_sq_le`).
* `exists_shift_of_channel` (step 3): `F (T x) = F (x − g) + C x`, `w g = 0`, `C` `w`-periodic:
  `X^(T) = [g] X`; the unit `± ζ_p^e` of Tan's theorem is `1` here.
* `exists_shift_of_prime`: for `w = r` prime the channel hypothesis follows from Kronecker
  descent (`KroneckerDescent.exists_chi_mul_eq`); `IsSDS.exists_channel_shift` for an SDS, and
  `IsSDS.shiftProfile`, the decidable `ShiftProfile` a search can use.
-/

@[expose] public section

open Polynomial Finset

namespace SignedDifferenceSets

namespace ChannelMultiplier

/-- If `(∑_(l<p) c_l ω^l) / n` is an algebraic integer, `ω` a primitive `p`-th root of unity,
`p` prime, then `n ∣ c_l − c_0`: `ℤ[ω]` is integrally closed. -/
theorem dvd_sub_of_isIntegral {p : ℕ} [hp : Fact p.Prime] {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (c : ℕ → ℤ) {n : ℤ} (hn : n ≠ 0)
    (hint : IsIntegral ℤ ((∑ l ∈ range p, (c l : ℂ) * ω ^ l) / n)) {l : ℕ} (hl : l < p) :
    n ∣ c l - c 0 := by
  classical
  have : NeZero ((p : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 hp.out.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  set K := CyclotomicField p ℚ
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  set ζ := IsCyclotomicExtension.zeta p ℚ K
  have hpos := hp.out.pos
  set ψ : K →ₐ[ℚ] ℂ := (hζ.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat hpos)).symm
    ⟨ω, (mem_primitiveRoots hpos).2 hω⟩ with hψdef
  have hψ : ψ ζ = ω := by
    rw [← hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ (cyclotomic.irreducible_rat hpos), hψdef,
      Equiv.apply_symm_apply]
  set γK : K := (∑ l ∈ range p, (c l : K) * ζ ^ l) / n
  have hγ : ψ γK = (∑ l ∈ range p, (c l : ℂ) * ω ^ l) / n := by
    have hz (z : ℤ) : ψ (z : K) = (z : ℂ) := map_intCast ψ z
    simp only [γK, map_div₀, map_sum, map_mul, map_pow, hz, hψ]
  have hintK : IsIntegral ℤ γK := by
    rw [← isIntegral_algHom_iff (ψ.restrictScalars ℤ) ψ.toRingHom.injective]
    change IsIntegral ℤ (ψ γK)
    rw [hγ]
    exact hint
  have hcl := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime hζ
  obtain ⟨y, hy⟩ := hcl.isIntegral_iff.1 hintK
  obtain ⟨P, hP⟩ : ∃ P : ℤ[X], aeval ζ P = (y : K) := by
    have hy2 : (y : K) ∈ (aeval ζ : ℤ[X] →ₐ[ℤ] K).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
    exact (AlgHom.mem_range _).1 hy2
  have hPγ : aeval ζ P = γK := by rw [hP]; exact hy
  -- reduce `P` modulo `X^p − 1`
  have hmon : (X ^ p - C 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hpos.ne'
  set P' := P %ₘ (X ^ p - C 1) with hP'def
  have hP'ω : aeval ω P' = (∑ l ∈ range p, (c l : ℂ) * ω ^ l) / n := by
    rw [hP'def, aeval_modByMonic_eq_self_of_root (by simp [hω.pow_eq_one]), ← hγ, ← hPγ, ← hψ]
    exact aeval_algHom_apply (ψ.restrictScalars ℤ) ζ P
  have hdegP' : P'.natDegree < p := by
    have h1 := natDegree_modByMonic_lt P hmon (by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at this
      exact hpos.ne' this)
    rwa [natDegree_X_pow_sub_C] at h1
  set S : ℤ[X] := ∑ l ∈ range p, C (c l) * X ^ l with hSdef
  set R : ℤ[X] := C n * P' - S with hRdef
  have hR : aeval ω R = 0 := by
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hS : aeval ω S = ∑ l ∈ range p, (c l : ℂ) * ω ^ l := by
      simp [hSdef, map_sum]
    rw [hRdef, map_sub, map_mul, aeval_C, hP'ω, hS, algebraMap_int_eq, eq_intCast,
      mul_div_cancel₀ _ hn', sub_self]
  have hdvd : cyclotomic p ℤ ∣ R := by
    rw [cyclotomic_eq_minpoly hω hpos]
    exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral hpos) hR
  obtain ⟨Q, hQ⟩ := hdvd
  have hdegS : S.natDegree < p := by
    rw [hSdef]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p - 1) fun i hi => ?_) ?_
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hi; omega)
    · omega
  have hdegR : R.natDegree < p :=
    lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) hdegP') hdegS)
  have hΦ0 : cyclotomic p ℤ ≠ 0 := cyclotomic_ne_zero p ℤ
  have hQC : Q = C (Q.coeff 0) := by
    by_cases hQ0 : Q = 0
    · rw [hQ0]; simp
    refine eq_C_of_natDegree_eq_zero ?_
    have h := natDegree_mul hΦ0 hQ0
    rw [← hQ, natDegree_cyclotomic, Nat.totient_prime hp.out] at h
    omega
  have hcoeff (j : ℕ) (hj : j < p) : R.coeff j = Q.coeff 0 := by
    rw [hQ, hQC, coeff_mul_C, cyclotomic_prime, finsetSum_coeff]
    simp [coeff_X_pow, hj]
  have hRj (j : ℕ) (hj : j < p) : R.coeff j = n * P'.coeff j - c j := by
    rw [hRdef, coeff_sub, coeff_C_mul, hSdef, finsetSum_coeff]
    simp [hj]
  have h1 := (hRj l hl).symm.trans ((hcoeff l hl).trans ((hcoeff 0 hpos).symm.trans (hRj 0 hpos)))
  exact ⟨P'.coeff l - P'.coeff 0, by linarith⟩

/-- On a finset `S`, a nonconstant integer `v` has `∑_(i,j ∈ S) (v_i − v_j)² ≥ 2(|S| − 1)`, and
equality makes `v` a constant plus `±` one indicator. -/
theorem exists_eq_add_ite_of_sum_sq_le {α : Type*} [DecidableEq α] (S : Finset α) (v : α → ℤ)
    {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : v a ≠ v b)
    (hle : ∑ i ∈ S, ∑ j ∈ S, (v i - v j) ^ 2 ≤ 2 * ((S.card : ℤ) - 1)) :
    (∑ i ∈ S, ∑ j ∈ S, (v i - v j) ^ 2 = 2 * ((S.card : ℤ) - 1)) ∧
    ∃ k ∈ S, ∃ c ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ i ∈ S, v i = c + if i = k then ε else 0 := by
  have hne : S.Nonempty := ⟨a, ha⟩
  obtain ⟨M, hM, hMmax⟩ := S.exists_max_image v hne
  obtain ⟨N, hN, hNmin⟩ := S.exists_min_image v hne
  have hlt : v N < v M := by
    have := hMmax a ha; have := hMmax b hb; have := hNmin a ha; have := hNmin b hb
    rcases lt_or_gt_of_ne hab with h | h <;> omega
  have hMN : M ≠ N := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  set T := (S.erase M).erase N with hT
  have hTcard : (T.card : ℤ) = S.card - 2 := by
    rw [hT, card_erase_of_mem (mem_erase.2 ⟨hMN.symm, hN⟩), card_erase_of_mem hM]
    have : 2 ≤ S.card := by
      have := card_le_card (show {M, N} ⊆ S by
        intro x hx; rcases mem_insert.1 hx with rfl | hx
        · exact hM
        · rw [mem_singleton.1 hx]; exact hN)
      rwa [card_pair hMN] at this
    omega
  have hsplit (f : α → ℤ) : ∑ i ∈ S, f i = f M + f N + ∑ i ∈ T, f i := by
    rw [← add_sum_erase S f hM, ← add_sum_erase (S.erase M) f (mem_erase.2 ⟨hMN.symm, hN⟩)]
    ring
  -- row sums
  set g : α → ℤ := fun i => ∑ j ∈ S, (v i - v j) ^ 2 with hg
  have hgT (i : α) : (v i - v M) ^ 2 + (v i - v N) ^ 2 + ∑ j ∈ T, (v i - v j) ^ 2 = g i := by
    simp only [hg]
    rw [hsplit (fun j => (v i - v j) ^ 2)]
  have hgM : g M = (v M - v N) ^ 2 + ∑ j ∈ T, (v M - v j) ^ 2 := by
    rw [← hgT M]; ring
  have hgN : g N = (v N - v M) ^ 2 + ∑ j ∈ T, (v N - v j) ^ 2 := by
    rw [← hgT N]; ring
  have hpos (i : α) (hi : i ∈ T) : 1 ≤ (v i - v M) ^ 2 + (v i - v N) ^ 2 := by
    by_contra h
    have h1 : (v i - v M) ^ 2 = 0 := by nlinarith [sq_nonneg (v i - v M), sq_nonneg (v i - v N)]
    have h2 : (v i - v N) ^ 2 = 0 := by nlinarith [sq_nonneg (v i - v M), sq_nonneg (v i - v N)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    omega
  have htot : ∑ i ∈ S, g i = g M + g N + ∑ i ∈ T, g i := hsplit g
  have hcol (i : α) : ∑ j ∈ T, (v i - v j) ^ 2 ≥ 0 := sum_nonneg fun _ _ => sq_nonneg _
  -- the column sums of `M` and `N` over `T`
  have hcolM : ∑ j ∈ T, (v M - v j) ^ 2 = ∑ j ∈ T, (v j - v M) ^ 2 :=
    sum_congr rfl fun j _ => by ring
  have hcolN : ∑ j ∈ T, (v N - v j) ^ 2 = ∑ j ∈ T, (v j - v N) ^ 2 :=
    sum_congr rfl fun j _ => by ring
  have hTsum : ∑ i ∈ T, g i = ∑ i ∈ T, ((v i - v M) ^ 2 + (v i - v N) ^ 2) +
      ∑ i ∈ T, ∑ j ∈ T, (v i - v j) ^ 2 := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (hgT i).symm
  have hTT : ∑ i ∈ T, ∑ j ∈ T, (v i - v j) ^ 2 ≥ 0 := sum_nonneg fun i _ => hcol i
  have hTlow : ∑ i ∈ T, ((v i - v M) ^ 2 + (v i - v N) ^ 2) ≥ T.card := by
    have := card_nsmul_le_sum T _ 1 (fun i hi => hpos i hi)
    simpa using this
  have hd : (v M - v N) ^ 2 ≥ 1 := by nlinarith
  have hMNsym : (v N - v M) ^ 2 = (v M - v N) ^ 2 := by ring
  have hsumMN : ∑ j ∈ T, (v j - v M) ^ 2 + ∑ j ∈ T, (v j - v N) ^ 2 =
      ∑ i ∈ T, ((v i - v M) ^ 2 + (v i - v N) ^ 2) := (sum_add_distrib).symm
  have hle' : ∑ i ∈ S, g i ≤ 2 * ((S.card : ℤ) - 1) := hle
  have hexp : ∑ i ∈ S, g i = 2 * (v M - v N) ^ 2 +
      2 * ∑ i ∈ T, ((v i - v M) ^ 2 + (v i - v N) ^ 2) + ∑ i ∈ T, ∑ j ∈ T, (v i - v j) ^ 2 := by
    rw [htot, hgM, hgN, hTsum, hcolM, hcolN, hMNsym, ← hsumMN]; ring
  rw [htot, hgM, hgN, hTsum, hcolM, hcolN, hMNsym] at hle'
  -- equality everywhere
  have hd1 : (v M - v N) ^ 2 = 1 := by nlinarith
  have hTT0 : ∑ i ∈ T, ∑ j ∈ T, (v i - v j) ^ 2 = 0 := by nlinarith
  have hTeq : ∑ i ∈ T, ((v i - v M) ^ 2 + (v i - v N) ^ 2 - 1) = 0 := by
    rw [sum_sub_distrib]; simp only [sum_const, nsmul_eq_mul, mul_one]; nlinarith
  have hTi (i : α) (hi : i ∈ T) : (v i - v M) ^ 2 + (v i - v N) ^ 2 = 1 := by
    have := (sum_eq_zero_iff_of_nonneg (fun j hj => by linarith [hpos j hj])).1 hTeq i hi
    linarith
  have hTij (i : α) (hi : i ∈ T) (j : α) (hj : j ∈ T) : v i = v j := by
    have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => hcol i)).1 hTT0 i hi
    have h00 := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v i - v j))).1 h0 j hj
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h00
    linarith
  have hMN1 : v M = v N + 1 := by
    have : (v M - v N - 1) * (v M - v N + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h <;> omega
  have hTval (i : α) (hi : i ∈ T) : v i = v M ∨ v i = v N := by
    have := hTi i hi
    rw [hMN1] at this ⊢
    have h3 : (v i - v N) * (v i - v N - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · right; linarith
    · left; linarith
  have hmemS (i : α) (hi : i ∈ S) : i = M ∨ i = N ∨ i ∈ T := by
    by_cases h1 : i = M
    · exact Or.inl h1
    by_cases h2 : i = N
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hi⟩⟩))
  refine ⟨by
    change ∑ i ∈ S, g i = _
    rw [hexp, hd1, hTT0]
    have : ∑ i ∈ T, ((v i - v M) ^ 2 + (v i - v N) ^ 2) = T.card := by
      rw [sum_congr rfl hTi]; simp
    rw [this, hTcard]; ring, ?_⟩
  by_cases hTe : ∃ i ∈ T, v i = v M
  · -- every `T` value is `v M`: `v = v M − [i = N]`
    obtain ⟨i0, hi0, hv0⟩ := hTe
    refine ⟨N, hN, v M, -1, Or.inr rfl, fun i hi => ?_⟩
    rcases hmemS i hi with rfl | rfl | hiT
    · simp [hMN]
    · simp; omega
    · have hne' : i ≠ N := (mem_erase.1 hiT).1
      simp [hne', hTij i hiT i0 hi0, hv0]
  · push Not at hTe
    refine ⟨M, hM, v N, 1, Or.inl rfl, fun i hi => ?_⟩
    rcases hmemS i hi with rfl | rfl | hiT
    · simp; omega
    · simp [hMN.symm]
    · have hne' : i ≠ M := (mem_erase.1 (mem_erase.1 hiT).2).1
      rcases hTval i hiT with h | h
      · exact absurd h (hTe i hiT)
      · simp [hne', h]

/-! ### Characters on `ZMod m` -/

section Cyclic

open ComplexConjugate

variable {m : ℕ} [NeZero m]

/-- The cross-correlation `W(x) = ∑_y G(y) F(y − x)`. -/
def cross (G F : ZMod m → ℤ) (x : ZMod m) : ℤ := ∑ y, G y * F (y - x)

theorem chi_cross (G F : ZMod m → ℤ) (u : ZMod m) :
    Descent.chi u (cross G F) = Descent.chi u G * conj (Descent.chi u F) := by
  have hc : conj (Descent.chi u F) = ∑ z, (F z : ℂ) * ZMod.stdAddChar (-(u * z)) := by
    simp only [Descent.chi, map_sum, map_mul, map_intCast, AddChar.map_neg_eq_conj]
  rw [hc, Descent.chi, Descent.chi, Finset.sum_mul_sum]
  simp only [cross, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.subLeft y) _ _ fun x => ?_
  simp only [Equiv.subLeft_apply]
  have : (ZMod.stdAddChar (u * x) : ℂ) =
      ZMod.stdAddChar (u * y) * ZMod.stdAddChar (-(u * (y - x))) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [this]; ring

theorem chi_add (u : ZMod m) (f g : ZMod m → ℤ) :
    Descent.chi u (fun x => f x + g x) = Descent.chi u f + Descent.chi u g := by
  simp only [Descent.chi, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem chi_intMul (u : ZMod m) (z : ℤ) (f : ZMod m → ℤ) :
    Descent.chi u (fun x => z * f x) = z * Descent.chi u f := by
  simp only [Descent.chi, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem chi_ite (u k : ZMod m) (ε : ℤ) :
    Descent.chi u (fun x => if x = k then ε else 0) = ε * ZMod.stdAddChar (u * k) := by
  simp [Descent.chi]

theorem isIntegral_stdAddChar (a : ZMod m) : IsIntegral ℤ (ZMod.stdAddChar a : ℂ) := by
  have h1 := (FieldDescent.isPrimitiveRoot_stdAddChar_one (m := m)).isIntegral
    (Nat.pos_of_ne_zero (NeZero.ne m))
  have : (ZMod.stdAddChar a : ℂ) = ZMod.stdAddChar (1 : ZMod m) ^ a.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [this]
  exact h1.pow _

/-- A function with period `s` has no character value at `u` with `u s ≠ 0`. -/
theorem chi_eq_zero_of_periodic {P : ZMod m → ℤ} {s : ZMod m} (hP : ∀ x, P (x + s) = P x)
    {u : ZMod m} (hu : u * s ≠ 0) : Descent.chi u P = 0 := by
  have h := FieldDescent.chi_translate u s P
  rw [show (fun h => P (h + s)) = P from funext hP] at h
  have hne : (ZMod.stdAddChar (u * -s) : ℂ) ≠ 1 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m)), Ne,
      ZMod.injective_stdAddChar.eq_iff, mul_neg, neg_eq_zero]
    exact hu
  have h2 : (1 - (ZMod.stdAddChar (u * -s) : ℂ)) * Descent.chi u P = 0 := by
    linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne.symm)

/-- No character value at any `u` with `u s ≠ 0` makes a function `s`-periodic. -/
theorem periodic_of_chi_eq_zero {H : ZMod m → ℤ} {s : ZMod m}
    (h : ∀ u, u * s ≠ 0 → Descent.chi u H = 0) (x : ZMod m) : H (x + s) = H x := by
  have h1 := KroneckerDescent.sum_chi_mul_stdAddChar H (x + s)
  have h2 := KroneckerDescent.sum_chi_mul_stdAddChar H x
  have heq : ∑ u, Descent.chi u H * ZMod.stdAddChar (-(u * (x + s))) =
      ∑ u, Descent.chi u H * ZMod.stdAddChar (-(u * x)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u * s = 0
    · rw [mul_add, hu, add_zero]
    · rw [h u hu, zero_mul, zero_mul]
  rw [h1, h2] at heq
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  exact_mod_cast mul_left_cancel₀ hm heq

/-- The subgroup `p z = 0` of `ZMod (p w)` is `{w j : j < p}`. -/
theorem sum_filter_mul_eq_zero {β : Type*} [AddCommMonoid β] {p w : ℕ} (hm : m = p * w)
    (hp : 0 < p) (hw : 0 < w) (h : ZMod m → β) :
    ∑ z, (if (p : ZMod m) * z = 0 then h z else 0) = ∑ j ∈ range p, h ((w * j : ℕ) : ZMod m) := by
  rw [← Finset.sum_filter]
  have hm' : m = w * p := hm.trans (mul_comm p w)
  have hval : ∀ u : ZMod m, (p : ZMod m) * u = 0 → u = ((w * (u.val / w) : ℕ) : ZMod m) :=
    fun u hu => by
      rw [Nat.mul_div_cancel' ((InertiaDescent.natCast_mul_eq_zero_iff hm' hp u).1 hu),
        ZMod.natCast_zmod_val]
  refine Finset.sum_nbij' (fun u => u.val / w) (fun j => ((w * j : ℕ) : ZMod m)) ?_ ?_ ?_ ?_ ?_
  · intro u _
    rw [mem_range, Nat.div_lt_iff_lt_mul hw, mul_comm p, ← hm']
    exact ZMod.val_lt u
  · intro j _
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← Nat.cast_mul, show p * (w * j) = m * j by rw [hm]; ring, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  · intro u hu
    exact (hval u (mem_filter.1 hu).2).symm
  · intro j hj
    have hlt : w * j < m := by
      rw [hm']
      exact Nat.mul_lt_mul_of_pos_left (mem_range.1 hj) hw
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left j hw]
  · intro u hu
    conv_lhs => rw [hval u (mem_filter.1 hu).2]


/-! ### Step 1: `n ∣ W(x + w) − W(x)` -/

variable {p w : ℕ} [hp : Fact p.Prime]

omit hp in
/-- `ω = ψ(w)` is a primitive `p`-th root of unity in `ZMod (p w)`. -/
theorem isPrimitiveRoot_stdAddChar_w (hm : m = p * w) :
    IsPrimitiveRoot (ZMod.stdAddChar ((w : ℕ) : ZMod m) : ℂ) p := by
  have h := (FieldDescent.isPrimitiveRoot_stdAddChar_one (m := m)).pow
    (Nat.pos_of_ne_zero (NeZero.ne m)) (hm.trans (mul_comm p w))
  rwa [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one] at h

/-- Step 1. If every channel value `χ_u(W)`, `w u ≠ 0`, is `n` times an algebraic integer and
`n` is prime to `w`, then `n ∣ W(x + w) − W(x)`. -/
theorem dvd_sub_of_channel (hm : m = p * w) {n : ℕ} (hn : n ≠ 0) (hnw : Nat.Coprime n w)
    {W : ZMod m → ℤ}
    (hW : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 → ∃ η : ℂ, IsIntegral ℤ η ∧ Descent.chi u W = n * η)
    (x : ZMod m) : (n : ℤ) ∣ W (x + w) - W x := by
  classical
  have hp1 := hp.out.one_lt
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  set ω : ℂ := ZMod.stdAddChar ((w : ℕ) : ZMod m) with hωdef
  have hω := isPrimitiveRoot_stdAddChar_w (p := p) hm
  set β : ℂ := ∑ j ∈ range p, (W (x + ((w * j : ℕ) : ZMod m)) : ℂ) * ω ^ j with hβ
  choose! η hηi hη using hW
  set Γ : ℂ := ∑ u, (if (w : ZMod m) * u = w then η u * ZMod.stdAddChar (-(u * x)) else 0)
    with hΓ
  have hw0 : (w : ZMod m) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hm]
    intro h
    have := Nat.le_of_dvd hw h
    nlinarith
  -- `w β = n Γ`
  have hkey : (w : ℂ) * β = n * Γ := by
    have h1 : (n : ℂ) * Γ = ∑ u, (if (w : ZMod m) * u = w then
        Descent.chi u W * ZMod.stdAddChar (-(u * x)) else 0) := by
      rw [hΓ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rw [hη u (by rw [hu]; exact hw0)]; ring
      · rw [mul_zero]
    rw [h1]
    have h2 : ∀ u, (if (w : ZMod m) * u = w then Descent.chi u W * ZMod.stdAddChar (-(u * x))
        else 0) = ∑ y, (W y : ℂ) *
          (if (w : ZMod m) * u = w then (ZMod.stdAddChar (u * (y - x)) : ℂ) else 0) := by
      intro u
      split_ifs
      · rw [Descent.chi, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [mul_assoc, ← AddChar.map_add_eq_mul]
        congr 2; ring
      · simp
    simp only [h2]
    rw [Finset.sum_comm]
    have h3 : ∀ y, ∑ u, (if (w : ZMod m) * u = w then (ZMod.stdAddChar (u * (y - x)) : ℂ)
        else 0) = (ZMod.stdAddChar (y - x) : ℂ) *
          (if (p : ZMod m) * (y - x) = 0 then (w : ℂ) else 0) := by
      intro y
      rw [← InertiaDescent.sum_stdAddChar_filter hm hp.out.pos hw (y - x), Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun u => ?_
      simp only [Equiv.subRight_apply]
      by_cases hu : (w : ZMod m) * u = w
      · have h0 : (w : ZMod m) * (u - 1) = 0 := by rw [mul_sub, mul_one, hu, sub_self]
        simp only [hu, h0, ite_true]
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      · have h0 : ¬ (w : ZMod m) * (u - 1) = 0 := fun h =>
          hu (by rw [mul_sub, mul_one, sub_eq_zero] at h; exact h)
        simp only [hu, h0, ite_false, mul_zero]
    simp only [← Finset.mul_sum, h3]
    have h4 : ∑ y, (W y : ℂ) * ((ZMod.stdAddChar (y - x) : ℂ) *
        (if (p : ZMod m) * (y - x) = 0 then (w : ℂ) else 0)) =
        (w : ℂ) * ∑ z, (if (p : ZMod m) * z = 0 then
          (W (x + z) : ℂ) * ZMod.stdAddChar z else 0) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
      simp only [Equiv.subRight_apply, add_sub_cancel]
      split_ifs <;> ring
    rw [h4, sum_filter_mul_eq_zero hm hp.out.pos hw, hβ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hωdef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, mul_comm (j : ZMod m)]
  -- `β / n = a β + b Γ` is integral
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hnw
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hβint : IsIntegral ℤ β := by
    refine IsIntegral.sum _ fun j _ => IsIntegral.mul ?_ ((isIntegral_stdAddChar _).pow _)
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := W (x + ((w * j : ℕ) : ZMod m)))
  have hΓint : IsIntegral ℤ Γ := by
    refine IsIntegral.sum _ fun u _ => ?_
    split_ifs with hu
    · exact (hηi u (by rw [hu]; exact hw0)).mul (isIntegral_stdAddChar _)
    · exact isIntegral_zero
  have hab' : (a : ℂ) * n + (b : ℂ) * w = 1 := by exact_mod_cast hab
  have hdiv : β / n = (a : ℂ) * β + (b : ℂ) * Γ := by
    rw [div_eq_iff hn']
    linear_combination (-β) * hab' + (b : ℂ) * hkey
  have hint : IsIntegral ℤ ((∑ l ∈ range p,
      ((fun j => W (x + ((w * j : ℕ) : ZMod m))) l : ℂ) * ω ^ l) / ((n : ℤ) : ℂ)) := by
    rw [Int.cast_natCast, ← hβ, hdiv]
    have := ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := a)).mul hβint).add
      ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := b)).mul hΓint)
    simpa using this
  have h := dvd_sub_of_isIntegral hω _ (Int.natCast_ne_zero.2 hn) hint hp1
  simpa using h

/-! ### Step 2: the trace form -/

/-- Step 2. If `n ∣ W(x + w) − W(x)` and `|χ_u(W)| = n` at every channel `u`, then
`χ_u(W) = ε n ψ(u k)` there, `ε = ±1`: `W/n` is `±[k]` modulo `w`-periodic functions
(`exists_eq_add_ite_of_sum_sq_le` on the coset of `k`). -/
theorem exists_chi_eq_of_channel (hm : m = p * w) {n : ℕ} (hn : n ≠ 0)
    {W : ZMod m → ℤ} (hdvd : ∀ x, (n : ℤ) ∣ W (x + w) - W x)
    (hnorm : ∀ u, (w : ZMod m) * u ≠ 0 →
      Descent.chi u W * conj (Descent.chi u W) = (n : ℂ) ^ 2) :
    ∃ (k : ZMod m) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ u, (w : ZMod m) * u ≠ 0 →
      Descent.chi u W = n * ε * ZMod.stdAddChar (u * k) := by
  classical
  have hp1 := hp.out.one_lt
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hpw0 : (p : ZMod m) * w = 0 := by rw [← Nat.cast_mul, ← hm, ZMod.natCast_self]
  -- the representative `ρ x` of `x` modulo `w`
  set ρ : ZMod m → ZMod m := fun x => ((x.val % w : ℕ) : ZMod m) with hρdef
  have hwm : w ∣ m := ⟨p, by rw [hm, mul_comm]⟩
  have hρ (x : ZMod m) : ρ (x + w) = ρ x := by
    simp only [hρdef]
    congr 1
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hwm,
      Nat.mod_eq_of_lt (show w < m by rw [hm]; nlinarith), Nat.add_mod_right]
  have hxρ (x : ZMod m) : x = ρ x + ((x.val / w : ℕ) : ZMod m) * w := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.mod_add_div x.val w]
    push_cast
    ring
  have hiter (x : ZMod m) (j : ℕ) : (n : ℤ) ∣ W (x + (j : ZMod m) * w) - W x := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hdvd (x + (j : ZMod m) * w)
      rw [show x + (j : ZMod m) * w + w = x + ((j + 1 : ℕ) : ZMod m) * w by push_cast; ring] at h
      have := dvd_add h ih
      rwa [sub_add_sub_cancel] at this
  have hρdvd (x : ZMod m) : (n : ℤ) ∣ W x - W (ρ x) := by
    have h := hiter (ρ x) (x.val / w)
    rwa [← hxρ x] at h
  set U : ZMod m → ℤ := fun x => (W x - W (ρ x)) / n with hUdef
  have hU (x : ZMod m) : W x = n * U x + W (ρ x) := by
    have := Int.ediv_mul_cancel (hρdvd x)
    simp only [hUdef]
    linarith
  have hchiU (u : ZMod m) (hu : (w : ZMod m) * u ≠ 0) :
      Descent.chi u W = n * Descent.chi u U := by
    have hW : W = fun x => (n : ℤ) * U x + W (ρ x) := funext hU
    rw [hW, chi_add, chi_intMul, chi_eq_zero_of_periodic (P := fun x => W (ρ x)) (s := w)
      (fun x => by simp only [hρ]) (by rwa [mul_comm]), add_zero, Int.cast_natCast]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hUnorm (u : ZMod m) (hu : (w : ZMod m) * u ≠ 0) :
      Descent.chi u U * conj (Descent.chi u U) = 1 := by
    have h := hnorm u hu
    rw [hchiU u hu, map_mul, Complex.conj_natCast] at h
    have h2 : (n : ℂ) ^ 2 * (Descent.chi u U * conj (Descent.chi u U) - 1) = 0 := by
      linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hn'))
  -- the autocorrelation of `U` is `δ` modulo `w`-periodic functions
  set A := cross U U with hAdef
  set R : ZMod m → ℤ := fun x => A x + (-1) * (if x = 0 then 1 else 0) with hRdef
  have hR (u : ZMod m) (hu : u * w ≠ 0) : Descent.chi u R = 0 := by
    rw [mul_comm] at hu
    rw [hRdef, chi_add, chi_intMul, chi_ite, hAdef, chi_cross, hUnorm u hu]
    simp
  have hRper := periodic_of_chi_eq_zero hR
  have hRj (j : ℕ) : R ((w * j : ℕ) : ZMod m) = R 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show ((w * (j + 1) : ℕ) : ZMod m) = ((w * j : ℕ) : ZMod m) + w by push_cast; ring,
        hRper, ih]
  have hwj (j : ℕ) (hj : j < p) : ((w * j : ℕ) : ZMod m) = 0 ↔ j = 0 := by
    rw [ZMod.natCast_eq_zero_iff, hm, mul_comm p w]
    constructor
    · intro h
      by_contra h0
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mul_dvd_mul_left hw h)
      omega
    · intro h; rw [h, mul_zero]; exact dvd_zero _
  set S2 : ℤ := ∑ x, U x * U x with hS2
  have hA0 : A 0 = S2 := by simp [hAdef, cross, hS2]
  clear_value S2
  have hAsum : ∑ z, (if (p : ZMod m) * z = 0 then A z else 0) = p * (S2 - 1) + 1 := by
    rw [sum_filter_mul_eq_zero hm hp.out.pos hw]
    have hAj (j : ℕ) (hj : j ∈ range p) :
        A ((w * j : ℕ) : ZMod m) = (S2 - 1) + if j = 0 then 1 else 0 := by
      have h := hRj j
      simp only [hRdef, ite_true, hA0] at h
      have hiff := hwj j (mem_range.1 hj)
      by_cases hj0 : j = 0
      · subst hj0; simp [hA0]
      · rw [ite_eq_right (mt hiff.1 hj0)] at h
        rw [ite_eq_right hj0]; linarith
    rw [sum_congr rfl hAj, sum_add_distrib, sum_const, card_range, sum_ite_eq']
    simp [hp.out.pos]
  -- the total `∑_x ∑_(p z = 0) (U x − U (x − z))² = 2 (p − 1)`
  set D : ZMod m → ℤ :=
    fun x => ∑ z, (if (p : ZMod m) * z = 0 then (U x - U (x - z)) ^ 2 else 0) with hDdef
  have hcardp : ∑ z : ZMod m, (if (p : ZMod m) * z = 0 then (1 : ℤ) else 0) = p := by
    rw [sum_filter_mul_eq_zero hm hp.out.pos hw]; simp
  have hDtot : ∑ x, D x = 2 * ((p : ℤ) - 1) := by
    have h1 : ∑ x, D x = ∑ z, (if (p : ZMod m) * z = 0 then 2 * S2 - 2 * A z else 0) := by
      rw [hDdef, Finset.sum_comm]
      refine sum_congr rfl fun z _ => ?_
      split_ifs
      · have e1 : ∑ x, U (x - z) * U (x - z) = S2 := by
          rw [hS2]; exact Fintype.sum_equiv (Equiv.subRight z) _ _ fun _ => rfl
        have e2 : ∑ x, U x * U (x - z) = A z := rfl
        have e3 : ∑ x, (U x - U (x - z)) ^ 2 = ∑ x, U x * U x + ∑ x, U (x - z) * U (x - z) -
            2 * ∑ x, U x * U (x - z) := by
          rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun x _ => by ring
        rw [e3, e1, e2, ← hS2]
        ring
      · simp
    have h2 : ∑ z : ZMod m, (if (p : ZMod m) * z = 0 then 2 * S2 - 2 * A z else 0) =
        2 * S2 * ∑ z : ZMod m, (if (p : ZMod m) * z = 0 then (1 : ℤ) else 0) -
          2 * ∑ z, (if (p : ZMod m) * z = 0 then A z else 0) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [h1, h2, hcardp, hAsum]
    ring
  have hDnn (x : ZMod m) : 0 ≤ D x :=
    sum_nonneg fun z _ => by split_ifs <;> positivity
  -- a coset where `U` is not constant
  obtain ⟨x0, z0, hz0, hne⟩ : ∃ x0 z0 : ZMod m, (p : ZMod m) * z0 = 0 ∧ U x0 ≠ U (x0 - z0) := by
    by_contra hc
    push Not at hc
    have : ∑ x, D x = 0 := sum_eq_zero fun x _ => sum_eq_zero fun z _ => by
      split_ifs with h
      · rw [hc x z h, sub_self]; ring
      · rfl
    rw [hDtot] at this
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  set S := univ.filter (fun y : ZMod m => (p : ZMod m) * (y - x0) = 0) with hSdef
  have hmemS (y : ZMod m) : y ∈ S ↔ (p : ZMod m) * (y - x0) = 0 := by simp [hSdef]
  have hDS (y : ZMod m) (hy : y ∈ S) : D y = ∑ y' ∈ S, (U y - U y') ^ 2 := by
    rw [hDdef, sum_filter]
    refine Fintype.sum_equiv (Equiv.subLeft y) _ _ fun z => ?_
    simp only [Equiv.subLeft_apply]
    have hy' := (hmemS y).1 hy
    have hiff : (p : ZMod m) * z = 0 ↔ (p : ZMod m) * (y - z - x0) = 0 := by
      rw [show y - z - x0 = (y - x0) - z by ring, mul_sub, hy', zero_sub, neg_eq_zero]
    by_cases h : (p : ZMod m) * z = 0
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h)]
  have hcardS : (S.card : ℤ) = p := by
    rw [← hcardp, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine Fintype.sum_equiv (Equiv.subRight x0) _ _ fun y => ?_
    simp only [Equiv.subRight_apply]
    split_ifs <;> simp
  have hle : ∑ y ∈ S, ∑ y' ∈ S, (U y - U y') ^ 2 ≤ 2 * ((S.card : ℤ) - 1) := by
    rw [← sum_congr rfl hDS, hcardS, ← hDtot]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hDnn y
  have hx0S : x0 ∈ S := by rw [hmemS, sub_self, mul_zero]
  have hz0S : x0 - z0 ∈ S := by
    rw [hmemS, show x0 - z0 - x0 = -z0 by ring, mul_neg, hz0, neg_zero]
  obtain ⟨hQ, k, hkS, c, ε, hε, hv⟩ := exists_eq_add_ite_of_sum_sq_le S U hx0S hz0S hne hle
  -- off `S`, `U` is constant on cosets
  have hout (y : ZMod m) (hy : y ∉ S) (z : ZMod m) (hz : (p : ZMod m) * z = 0) :
      U y = U (y - z) := by
    have hsplit := sum_filter_add_sum_filter_not univ (fun y => y ∈ S) D
    have hS' : univ.filter (fun y => y ∈ S) = S := by ext; simp
    rw [hS', sum_congr rfl hDS, hQ, hcardS, hDtot] at hsplit
    have h0 : ∑ y ∈ univ.filter (fun y => y ∉ S), D y = 0 := by linarith
    have hy0 := (sum_eq_zero_iff_of_nonneg (fun y _ => hDnn y)).1 h0 y (by simp [hy])
    have hz' := (sum_eq_zero_iff_of_nonneg (fun z _ => by
      split_ifs <;> positivity)).1 hy0 z (mem_univ _)
    rw [ite_eq_left hz] at hz'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hz'
    linarith
  set C : ZMod m → ℤ := fun y => U y - if y = k then ε else 0 with hCdef
  have hCper (y : ZMod m) : C (y + w) = C y := by
    have hS : y + w ∈ S ↔ y ∈ S := by
      rw [hmemS, hmemS, show y + w - x0 = (y - x0) + w by ring, mul_add, hpw0, add_zero]
    by_cases hy : y ∈ S
    · simp only [hCdef]
      rw [hv y hy, hv (y + w) (hS.2 hy)]
      ring
    · have hky : y ≠ k := fun h => hy (h ▸ hkS)
      have hkyw : y + w ≠ k := fun h => hy (hS.1 (h ▸ hkS))
      simp only [hCdef, ite_eq_right hky, ite_eq_right hkyw]
      have := hout (y + w) (mt hS.1 hy) w hpw0
      rw [add_sub_cancel_right] at this
      rw [this]
  refine ⟨k, ε, hε, fun u hu => ?_⟩
  have hUC : U = fun y => C y + (if y = k then ε else 0) := by
    funext y; simp only [hCdef]; ring
  rw [hchiU u hu, hUC, chi_add, chi_eq_zero_of_periodic hCper (by rwa [mul_comm]), chi_ite,
    zero_add]
  ring

/-! ### Step 3: the multiplier on the channel -/

omit hp in
/-- `w (j w) ≠ 0` in `ZMod (p w)` for `p ∤ j`, `gcd(p, w) = 1`. -/
theorem natCast_mul_ne_zero_of_coprime (hm : m = p * w) (hpw : Nat.Coprime p w) {j : ℕ}
    (hj : ¬ p ∣ j) : (w : ZMod m) * ((j : ZMod m) * (w : ZMod m)) ≠ 0 := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  rw [show (w : ZMod m) * ((j : ZMod m) * (w : ZMod m)) = ((w * (j * w) : ℕ) : ZMod m) by
      push_cast; ring,
    Ne, ZMod.natCast_eq_zero_iff, hm, show w * (j * w) = (j * w) * w by ring]
  intro h
  have h2 := Nat.dvd_of_mul_dvd_mul_right hw h
  exact hj ((Nat.Coprime.dvd_mul_right hpw).1 h2)

/-- **The channel multiplier (Tan 2018 Thm 3.4, channel form).** On `ZMod (p w)`, `p` prime,
`gcd(p, w) = 1`, let `F` have autocorrelation `n [g = 0] + μ`, `gcd(n, w) = 1`, and let `T` be a
unit with `T ≡ 1 (mod p)` (`w T = w`). If at every channel character `u` (`w u ≠ 0`)
`χ_u(F(T ·)) · conj χ_u(F) = n η_u` with `η_u` an algebraic integer, then `F(T ·)` is a
translate of `F` by an element `g` of the `w`-part (`w g = 0`) modulo `w`-periodic functions:
`F (T x) = F (x − g) + C x`, `C (x + w) = C x`. The unit `± ζ_p^e` of Tan's theorem is `1`. -/
theorem exists_shift_of_channel (hm : m = p * w) (hpw : Nat.Coprime p w) {F : ZMod m → ℤ}
    {n : ℕ} {μ : ℤ} (hn : n ≠ 0) (hnw : Nat.Coprime n w)
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ) (hT : (w : ZMod m) * T = w)
    (hrel : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 → ∃ η : ℂ, IsIntegral ℤ η ∧
      Descent.chi u (fun x => F (T * x)) * conj (Descent.chi u F) = n * η) :
    ∃ g : ZMod m, (w : ZMod m) * g = 0 ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + w) = C x) ∧
      ∀ x, F (T * x) = F (x - g) + C x := by
  classical
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  set G : ZMod m → ℤ := fun x => F (T * x) with hGdef
  set W := cross G F with hWdef
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu0 (u : ZMod m) (hu : (w : ZMod m) * u ≠ 0) : u ≠ 0 := fun h => hu (by rw [h, mul_zero])
  have hFn (u : ZMod m) (hu : u ≠ 0) : Descent.chi u F * conj (Descent.chi u F) = n := by
    have := Descent.chi_mul_conj_eq hF hu
    exact_mod_cast this
  have hGchi (u : ZMod m) : Descent.chi u G = Descent.chi (u * ((T⁻¹ : (ZMod m)ˣ) : ZMod m)) F :=
    KroneckerDescent.chi_comp_mul u T F
  have hGn (u : ZMod m) (hu : u ≠ 0) : Descent.chi u G * conj (Descent.chi u G) = n := by
    rw [hGchi]
    refine hFn _ fun h => hu ?_
    have := congrArg (· * (T : ZMod m)) h
    simpa [mul_assoc] using this
  have hdvd := dvd_sub_of_channel (p := p) hm hn hnw (W := W) fun u hu => by
    obtain ⟨η, hη, he⟩ := hrel u hu
    exact ⟨η, hη, by rw [hWdef, chi_cross]; exact he⟩
  have hnorm (u : ZMod m) (hu : (w : ZMod m) * u ≠ 0) :
      Descent.chi u W * conj (Descent.chi u W) = (n : ℂ) ^ 2 := by
    rw [hWdef, chi_cross, map_mul, Complex.conj_conj]
    calc _ = (Descent.chi u G * conj (Descent.chi u G)) *
          (Descent.chi u F * conj (Descent.chi u F)) := by ring
      _ = _ := by rw [hGn u (hu0 u hu), hFn u (hu0 u hu)]; ring
  obtain ⟨k, ε, hε, hchiW⟩ := exists_chi_eq_of_channel (p := p) hm hn hdvd hnorm
  -- `χ_u(G) = ε ψ(u k) χ_u(F)` on the channel
  have hGrel (u : ZMod m) (hu : (w : ZMod m) * u ≠ 0) :
      Descent.chi u G = ε * ZMod.stdAddChar (u * k) * Descent.chi u F := by
    have h := hchiW u hu
    rw [hWdef, chi_cross] at h
    have h2 : Descent.chi u G * conj (Descent.chi u F) * Descent.chi u F =
        n * ε * ZMod.stdAddChar (u * k) * Descent.chi u F := by rw [h]
    have hF' := hFn u (hu0 u hu)
    have h3 : (n : ℂ) * (Descent.chi u G - ε * ZMod.stdAddChar (u * k) * Descent.chi u F) = 0 := by
      linear_combination h2 - Descent.chi u G * hF'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hn')
  set H : ZMod m → ℤ := fun x => G x + (-ε) * F (x - k) with hHdef
  have hHper : ∀ x, H (x + w) = H x := periodic_of_chi_eq_zero fun u hu => by
    rw [mul_comm] at hu
    have htr := FieldDescent.chi_translate u (-k) F
    simp only [← sub_eq_add_neg, neg_neg] at htr
    rw [hHdef, chi_add, chi_intMul, htr, hGrel u hu]
    push_cast
    ring
  -- `ε ψ(j w k) = 1` for `p ∤ j`: `χ_(j w)(G) = χ_(j w)(F)` since `w T = w`
  have hjw (j : ℕ) (hj : ¬ p ∣ j) :
      (ε : ℂ) * ZMod.stdAddChar ((j : ZMod m) * (w : ZMod m) * k) = 1 := by
    have hu := natCast_mul_ne_zero_of_coprime hm hpw hj
    have hTinv : (j : ZMod m) * (w : ZMod m) * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) =
        (j : ZMod m) * (w : ZMod m) := by
      calc (j : ZMod m) * (w : ZMod m) * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) =
            (j : ZMod m) * (w * T) * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [hT]
        _ = (j : ZMod m) * (w : ZMod m) := by rw [mul_assoc, mul_assoc, ← Units.val_mul]; simp
    have h := hGrel _ hu
    rw [hGchi, hTinv] at h
    have hF0 : Descent.chi ((j : ZMod m) * (w : ZMod m)) F ≠ 0 := by
      intro h0
      have := hFn _ (hu0 _ hu)
      rw [h0, zero_mul] at this
      exact hn' this.symm
    have h2 : ((ε : ℂ) * ZMod.stdAddChar ((j : ZMod m) * (w : ZMod m) * k) - 1) *
        Descent.chi ((j : ZMod m) * (w : ZMod m)) F = 0 := by linear_combination -h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hF0)
  have hp1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp.out
  have h1 := hjw 1 hp1
  simp only [Nat.cast_one, one_mul] at h1
  have hεsq : (ε : ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hψinj (a : ZMod m) (ha : (ZMod.stdAddChar a : ℂ) = 1) : a = 0 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m))] at ha
    exact ZMod.injective_stdAddChar ha
  by_cases hp2 : p = 2
  · -- `p = 2`: `ε = −1` moves `k` by `w`
    rcases hε with rfl | rfl
    · have hk : (w : ZMod m) * k = 0 := hψinj _ (by simpa using h1)
      exact ⟨k, hk, H, hHper, fun x => by simp only [hHdef, hGdef]; ring⟩
    · subst hp2
      have hωm : (ZMod.stdAddChar ((w : ℕ) : ZMod m) : ℂ) = -1 :=
        (isPrimitiveRoot_stdAddChar_w (p := 2) hm).eq_neg_one_of_two_right
      have hwodd : Odd w := by
        rcases Nat.even_or_odd w with h | h
        · exact absurd (Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.1 h) hpw)
            (by norm_num)
        · exact h
      have hww : (ZMod.stdAddChar ((w : ZMod m) * (w : ZMod m)) : ℂ) = -1 := by
        rw [show (w : ZMod m) * (w : ZMod m) = w • (w : ZMod m) by rw [nsmul_eq_mul],
          AddChar.map_nsmul_eq_pow, hωm, hwodd.neg_one_pow]
      have h2w : (2 : ZMod m) * (w : ZMod m) = 0 := by
        rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by norm_num, ← Nat.cast_mul, ← hm,
          ZMod.natCast_self]
      have hk : (w : ZMod m) * (k + w) = 0 := by
        apply hψinj
        rw [mul_add, AddChar.map_add_eq_mul, hww]
        push_cast at h1
        linear_combination h1
      refine ⟨k + w, hk, fun x => H x - F (x - k) - F (x - (k + w)), fun x => ?_, fun x => ?_⟩
      · have e1 : x + w - (k + w) = x - k := by ring
        have e2 : x + w - k = x - (k + w) := by linear_combination h2w
        simp only [hHper, e1, e2]
        ring
      · simp only [hHdef, hGdef]
        push_cast
        ring
  · -- `p` odd: `j = 2` too, so `ε = 1` and `w k = 0`
    have hp2' : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
    have h2 := hjw 2 hp2'
    have hsq : (ZMod.stdAddChar (((2 : ℕ) : ZMod m) * (w : ZMod m) * k) : ℂ) =
        ZMod.stdAddChar ((w : ZMod m) * k) * ZMod.stdAddChar ((w : ZMod m) * k) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
    rw [hsq] at h2
    have hψk : (ZMod.stdAddChar ((w : ZMod m) * k) : ℂ) = ε := by
      linear_combination (ε : ℂ) * h1 - ZMod.stdAddChar ((w : ZMod m) * k) * hεsq
    have hε1 : (ε : ℂ) = 1 := by
      rw [hψk] at h2
      linear_combination h2 - (ε : ℂ) * hεsq
    have hεZ : ε = 1 := by exact_mod_cast hε1
    have hk : (w : ZMod m) * k = 0 := hψinj _ (by rw [hψk, hε1])
    subst hεZ
    exact ⟨k, hk, H, hHper, fun x => by simp only [hHdef, hGdef]; ring⟩

/-! ### `V = ZMod r`, `r` prime: the hypothesis from Kronecker descent -/

/-- **Tan 2018 Thm 3.4 for `V = ZMod r`** (`r ≠ p` prime). On `ZMod (p r)`, `F` with
autocorrelation `n [g = 0] + μ`, `r ∤ n`, and a unit `T ≡ 1 (mod p)` (`r T = r`) such that for each
prime `q ∣ n` some `q^a ∣ p r` has `T ≡ q^e (mod p r / q^a)` (`T` fixes every prime ideal above
`n`). Then `F (T x) = F (x − g) + C x` with `r g = 0` and `C` `r`-periodic. -/
theorem exists_shift_of_prime {r : ℕ} (hm : m = p * r) (hr : r.Prime) (hpr : p ≠ r)
    {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0) (hnr : ¬ r ∣ n)
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ) (hT : (r : ZMod m) * T = r)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ a e : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ e [MOD m / q ^ a]) :
    ∃ g : ZMod m, (r : ZMod m) * g = 0 ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + r) = C x) ∧
      ∀ x, F (T * x) = F (x - g) + C x := by
  classical
  have hpw : Nat.Coprime p r := (Nat.coprime_primes hp.out hr).2 hpr
  have hnw : Nat.Coprime n r := ((Nat.Prime.coprime_iff_not_dvd hr).2 hnr).symm
  have hm1 : 1 < m := by rw [hm]; nlinarith [hp.out.two_le, hr.two_le]
  obtain ⟨ε, j, hε, hchi⟩ := KroneckerDescent.exists_chi_mul_eq hm1 hn hF T hq
  have hrT : (r : ZMod m) * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) = r := by
    calc (r : ZMod m) * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) =
          (r : ZMod m) * T * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [hT]
      _ = r := by rw [mul_assoc, ← Units.val_mul]; simp
  have : Fact (1 < m) := ⟨hm1⟩
  refine exists_shift_of_channel hm hpw hn hnw hF T hT fun u hu => ?_
  rw [KroneckerDescent.chi_comp_mul u T F]
  by_cases hunit : IsUnit u
  · set v : (ZMod m)ˣ := hunit.unit * T⁻¹ with hvdef
    have hv : (v : ZMod m) = u * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) := by simp [hvdef]
    have hvT : (v : ZMod m) * T = u := by
      rw [hvdef, Units.val_mul, mul_assoc, ← Units.val_mul]; simp
    have h := hchi v
    rw [hvT] at h
    have hvn := Descent.chi_mul_conj_eq hF v.ne_zero
    refine ⟨ε * ZMod.stdAddChar (-((v : ZMod m) * (j : ZMod m))), ?_, ?_⟩
    · rcases hε with rfl | rfl
      · rw [one_mul]; exact isIntegral_stdAddChar _
      · rw [neg_one_mul]; exact (isIntegral_stdAddChar _).neg
    · have hεc : conj ε = ε := by rcases hε with rfl | rfl <;> simp
      rw [← hv, h, map_mul, map_mul, hεc, ← AddChar.map_neg_eq_conj]
      have : (n : ℂ) = Descent.chi (v : ZMod m) F * conj (Descent.chi (v : ZMod m) F) := by
        exact_mod_cast hvn.symm
      rw [this]
      ring
  · rcases InertiaDescent.mul_eq_zero_or_of_not_isUnit hm hp.out hr hunit with h | h
    · exact absurd h hu
    · have hm' : m = r * p := hm.trans (mul_comm p r)
      have hdvd := (InertiaDescent.natCast_mul_eq_zero_iff hm' hp.out.pos u).1 h
      have hu' : u = (r : ZMod m) * ((u.val / r : ℕ) : ZMod m) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val u, ← Nat.mul_div_cancel' hdvd]
        push_cast; ring
      have huT : u * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) = u := by
        rw [hu', mul_right_comm, hrT]
      refine ⟨1, isIntegral_one, ?_⟩
      rw [huT, mul_one]
      exact_mod_cast Descent.chi_mul_conj_eq hF (fun h0 => hu (by rw [h0, mul_zero]))

omit [NeZero m] hp in
/-- The difference profile of a channel is invariant: `F (T x + i w) − F (T x) =
F (x − g + i w) − F (x − g)` (the periodic part cancels). -/
theorem sub_eq_of_shift {F C : ZMod m → ℤ} {T g : ZMod m} (hT : (w : ZMod m) * T = w)
    (hC : ∀ x, C (x + w) = C x) (h : ∀ x, F (T * x) = F (x - g) + C x) (x : ZMod m) (i : ℕ) :
    F (T * x + i * w) - F (T * x) = F (x - g + i * w) - F (x - g) := by
  have hCi (y : ZMod m) (i : ℕ) : C (y + i * w) = C y := by
    induction i with
    | zero => simp
    | succ i ih => rw [show y + ((i + 1 : ℕ) : ZMod m) * w = y + i * w + w by push_cast; ring,
        hC, ih]
  have e : T * x + i * w = T * (x + i * w) := by
    rw [mul_add, show T * (i * w) = i * (w * T) by ring, hT]
  rw [e, h, h, hCi, show x + i * w - g = x - g + i * w by ring]
  ring

end Cyclic

/-! ### The decidable channel profile -/

/-- The channel shape as a decidable condition: some `g` with `r g = 0` has
`F (T x + i r) − F (T x) = F (x − g + i r) − F (x − g)` for all `x` and `i < p`. -/
def ShiftProfile {m : ℕ} (F : ZMod m → ℤ) (T : ZMod m) (r p : ℕ) : Prop :=
  ∃ g : ZMod m, (r : ZMod m) * g = 0 ∧ ∀ x : ZMod m, ∀ i ∈ List.range p,
    F (T * x + i * r) - F (T * x) = F (x - g + i * r) - F (x - g)

instance {m : ℕ} [NeZero m] (F : ZMod m → ℤ) (T : ZMod m) (r p : ℕ) :
    Decidable (ShiftProfile F T r p) := by
  unfold ShiftProfile; infer_instance

end ChannelMultiplier

open ChannelMultiplier

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- **Tan 2018 Thm 3.4 for an SDS** (channel order `p`, `V = ZMod r`). Let `φ : G → ZMod (p r)` be
onto (fibres `c`), `p ≠ r` primes, `n = k − λ > 0`, `r ∤ n`, and `T` a unit with `r T = r`
(`T ≡ 1 mod p`) such that every prime `q ∣ n` has `T ≡ q^e (mod p r / q^a)` for some `q^a ∣ p r`.
Then the contraction `F = contract φ D` has `F (T x) = F (x − g) + C x`, `r g = 0`, `C`
`r`-periodic: the channel `X = ∑ F(j, ·) ζ^j ∈ ℤ[ζ_p][ZMod r]` has `X^(T) = [g] X`. -/
theorem IsSDS.exists_channel_shift (hD : IsSDS k lam D) {p r c m : ℕ} [Fact p.Prime] [NeZero m]
    (hm : m = p * r) (hr : r.Prime) (hpr : p ≠ r) (φ : G →+ ZMod m) (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * m) (hn : 0 < (k : ℤ) - lam) (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam)
    (T : (ZMod m)ˣ) (hT : (r : ZMod m) * T = r)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ e [MOD m / q ^ a]) :
    ∃ g : ZMod m, (r : ZMod m) * g = 0 ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + r) = C x) ∧
      ∀ x, contract φ D (T * x) = contract φ D (x - g) + C x := by
  have hcardH : Fintype.card G = c * Fintype.card (ZMod m) := by rw [ZMod.card]; exact hcard
  have hnZ : (((k : ℤ) - lam).toNat : ℤ) = (k : ℤ) - lam := Int.toNat_of_nonneg hn.le
  have hA : ∀ g, ∑ h, contract φ D h * contract φ D (h + g) =
      (if g = 0 then ((((k : ℤ) - lam).toNat : ℕ) : ℤ) else 0) + lam * c := by
    intro g
    rw [hnZ]
    by_cases hg : g = 0
    · subst hg
      simp only [add_zero, ite_true]
      rw [hD.contract_sq φ, card_fibre_eq hφ hcardH, Nat.cast_sub (one_le_of_card hcardH),
        Nat.cast_one]
      ring
    · rw [hD.contract_autocorr φ g hg, card_fibre_eq hφ hcardH, ite_eq_right hg, zero_add]
  refine exists_shift_of_prime hm hr hpr (by omega) (fun h => hnr ?_) hA T hT
    fun q hq' hqn => hq q hq' (by rw [← hnZ]; exact_mod_cast hqn)
  rw [← hnZ]; exact_mod_cast h

/-- The row form: under `IsSDS.exists_channel_shift`'s hypotheses the contraction has the
decidable `ShiftProfile`. -/
theorem IsSDS.shiftProfile (hD : IsSDS k lam D) {p r c m : ℕ} [Fact p.Prime] [NeZero m]
    (hm : m = p * r) (hr : r.Prime) (hpr : p ≠ r) (φ : G →+ ZMod m) (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * m) (hn : 0 < (k : ℤ) - lam) (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam)
    (T : (ZMod m)ˣ) (hT : (r : ZMod m) * T = r)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ e [MOD m / q ^ a]) :
    ShiftProfile (contract φ D) T r p := by
  obtain ⟨g, hg, C, hC, h⟩ := hD.exists_channel_shift hm hr hpr φ hφ hcard hn hnr T hT hq
  exact ⟨g, hg, fun x i _ => sub_eq_of_shift hT hC h x i⟩

end SignedDifferenceSets
