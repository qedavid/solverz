module

public import SignedDifferenceSets.FieldDescent
public import SignedDifferenceSets.CosetSearch

/-!
# Kronecker descent for character values (H117)

The coset sums `f` of an SDS on a cyclic quotient `ZMod m` give `X = ∑ f(h) ζ^h` with `X X̄ = n`
(`FieldDescent.mul_elt_neg_eq`). If `σ ζ = ζ^t` and `t` is a power of each prime `q ∣ n` modulo
the `q`-free part of `m`, `σ` fixes every prime ideal over `n`, so `σ X = η X` with `η = ± ζ^j`
(`smul_elt_eq`: FieldDescent's S1–S4 for any such `t`, ramified or not; Kronecker). On the
characters `χ_u(f) = ∑ f(h) ζ^(u h)` this reads `χ_(u t)(f) = ε ζ^(u j) χ_u(f)` for every unit `u`,
with one sign `ε` and one `j` (`exists_chi_mul_eq`). On `ZMod p`, `p` an odd prime, with `t ≠ 1`
of odd order, `ε = 1` and a translate of `f` is fixed by `x ↦ t x`
(`exists_translate_fixed_of_prime`), whether or not `p ∣ n`: C10's conclusion on a ramified
prime quotient. `not_hasSDS_of_rcosetRow` closes a row by it and the coset search (A7).
-/

@[expose] public section

open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal ComplexConjugate
open scoped Pointwise

namespace SignedDifferenceSets

namespace KroneckerDescent

open FieldDescent

variable {m : ℕ} [NeZero m]

section Field

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]

/-- Kronecker descent: if `σ ↦ t` and for every prime `q ∣ n` some `q^a ∣ m` has
`t ≡ q^e (mod m / q^a)`, then `σ X = η X` with `η` a root of unity, `X = ∑ f(h) ζ^h`. -/
theorem smul_elt_eq (σ : Gal(K/ℚ)) {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hm : 1 < m) (hn : n ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ a e : ℕ, q ^ a ∣ m ∧ (galEquivZMod m K σ : ZMod m).val ≡ q ^ e [MOD m / q ^ a]) :
    ∃ η : 𝓞 K, η ^ (if Even m then m else 2 * m) = 1 ∧ σ • elt K f = η * elt K f := by
  classical
  have hXX := mul_elt_neg_eq (K := K) hm hf
  have hXn : elt K f ∣ (n : 𝓞 K) := ⟨elt K (fun h => f (-h)), by rw [hXX, Int.cast_natCast]⟩
  have hX0 : elt K f ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hXX
    exact hn (by exact_mod_cast hXX.symm)
  have hfixP : ∀ P : Ideal (𝓞 K), P.IsMaximal → (n : 𝓞 K) ∈ P → σ • P = P := by
    intro P hP hnP
    have := hP.isPrime
    obtain ⟨q, hq', hqn, hqP⟩ := exists_prime_mem P hn hnP
    obtain ⟨a, e, ha, he⟩ := hq q hq' hqn
    have : Fact q.Prime := ⟨hq'⟩
    exact smul_eq_self_of_pow (q := q) (a := a) (m'' := m / q ^ a) (e := e)
      (Nat.mul_div_cancel' ha).symm P hqP σ ((ZMod.natCast_eq_natCast_iff' _ _ _).2 he)
  have hσX : σ • elt K f ∣ (n : 𝓞 K) := by
    obtain ⟨Y, hY⟩ := hXn
    refine ⟨σ • Y, ?_⟩
    rw [← smul_mul', ← hY]
    exact (map_natCast (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) n).symm
  have hassoc : Associated (elt K f) (σ • elt K f) :=
    associated_of_forall_smul hn hXn hσX fun P hP hnP => ⟨σ, hfixP P hP hnP, rfl⟩
  have hnorm : ∀ φ : K →+* ℂ, ‖φ ((elt K f : 𝓞 K) : K)‖ = ‖φ ((σ • elt K f : 𝓞 K) : K)‖ := by
    intro φ
    have h1 := norm_sq_elt (K := K) hm hf φ
    have h2 := norm_sq_elt (K := K) hm hf (φ.comp (σ : K →+* K))
    rw [coe_smul]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.trans h2.symm)
  exact exists_root_of_associated (m := m) hassoc hnorm hX0

end Field

/-- Kronecker descent on characters: for `t` as in `smul_elt_eq`, one sign `ε` and one `j` give
`χ_(u t)(f) = ε ζ^(u j) χ_u(f)` at every unit `u`. -/
theorem exists_chi_mul_eq {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hm : 1 < m) (hn : n ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) (t : (ZMod m)ˣ)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ a e : ℕ, q ^ a ∣ m ∧ (t : ZMod m).val ≡ q ^ e [MOD m / q ^ a]) :
    ∃ (ε : ℂ) (j : ℕ), (ε = 1 ∨ ε = -1) ∧ ∀ u : (ZMod m)ˣ,
      Descent.chi ((u : ZMod m) * (t : ZMod m)) f =
        ε * ZMod.stdAddChar ((u : ZMod m) * (j : ZMod m)) * Descent.chi u f := by
  classical
  have : NeZero ((m : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 (NeZero.ne m)⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  set K := CyclotomicField m ℚ
  set σ : Gal(K/ℚ) := (galEquivZMod m K).symm t with hσdef
  have hσ : galEquivZMod m K σ = t := by rw [hσdef, MulEquiv.apply_symm_apply]
  obtain ⟨η, hη, hσX⟩ := smul_elt_eq (K := K) σ hm hn hf (by rw [hσ]; exact hq)
  obtain ⟨j, hj⟩ := eq_pow_or_eq_neg_pow (m := m) hη
  -- the value of `ρ` on both sides, for `ρ ζ = ψ(u)`
  have key : ∀ u : (ZMod m)ˣ, ∀ ρ : 𝓞 K →+* ℂ,
      ρ (zetaChar m K 1) = ZMod.stdAddChar (u : ZMod m) →
        Descent.chi ((u : ZMod m) * (t : ZMod m)) f = ρ η * Descent.chi u f := by
    intro u ρ hρ
    have h1 := ringHom_elt (ρ.comp (MulSemiringAction.toRingHom _ _ σ))
      (ringHom_comp_smul ρ hρ σ) f
    rw [hσ, RingHom.comp_apply, MulSemiringAction.toRingHom_apply, hσX, map_mul,
      ringHom_elt ρ hρ] at h1
    exact h1.symm
  have hpow : ∀ u : (ZMod m)ˣ, ∀ ρ : 𝓞 K →+* ℂ,
      ρ (zetaChar m K 1) = ZMod.stdAddChar (u : ZMod m) →
        ρ ((zeta_spec m ℚ K).toInteger ^ j) =
          ZMod.stdAddChar ((u : ZMod m) * (j : ZMod m)) := by
    intro u ρ hρ
    rw [map_pow, ← zetaChar_one, hρ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  rcases hj with hj | hj
  · refine ⟨1, j, Or.inl rfl, fun u => ?_⟩
    obtain ⟨ρ, hρ⟩ := exists_ringHom (K := K) u
    rw [key u ρ hρ, hj, hpow u ρ hρ, one_mul]
  · refine ⟨-1, j, Or.inr rfl, fun u => ?_⟩
    obtain ⟨ρ, hρ⟩ := exists_ringHom (K := K) u
    rw [key u ρ hρ, hj, map_neg, hpow u ρ hρ, neg_one_mul]

/-- Fourier inversion on `ZMod m`: `∑_u χ_u(f) ζ^(−u x) = m f(x)`. -/
theorem sum_chi_mul_stdAddChar (f : ZMod m → ℤ) (x : ZMod m) :
    ∑ u, Descent.chi u f * ZMod.stdAddChar (-(u * x)) = (m : ℂ) * f x := by
  have h1 : ∀ u : ZMod m, Descent.chi u f * ZMod.stdAddChar (-(u * x)) =
      ∑ h, (f h : ℂ) * ZMod.stdAddChar (u * (h - x)) := by
    intro u
    rw [Descent.chi, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Descent.sum_stdAddChar_mul, sub_eq_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- `χ_u(f(t ·)) = χ_(u t⁻¹)(f)` for a unit `t`. -/
theorem chi_comp_mul (u : ZMod m) (t : (ZMod m)ˣ) (f : ZMod m → ℤ) :
    Descent.chi u (fun h => f ((t : ZMod m) * h)) =
      Descent.chi (u * ((t⁻¹ : (ZMod m)ˣ) : ZMod m)) f := by
  unfold Descent.chi
  refine Fintype.sum_bijective (fun h => (t : ZMod m) * h) (Units.mulLeft_bijective t) _ _
    fun h => ?_
  congr 2
  rw [mul_assoc u, ← mul_assoc ((t⁻¹ : (ZMod m)ˣ) : ZMod m), Units.inv_mul, one_mul]

/-- `χ_u(f) ≠ 0` at a unit `u` when `f` has autocorrelation `n [g = 0] + μ`, `n ≠ 0`. -/
theorem chi_ne_zero {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hm : 1 < m) (hn : n ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) (u : (ZMod m)ˣ) :
    Descent.chi (u : ZMod m) f ≠ 0 := by
  have : Fact (1 < m) := ⟨hm⟩
  intro h0
  have h := Descent.chi_mul_conj_eq hf u.ne_zero
  rw [h0, zero_mul] at h
  exact hn (by exact_mod_cast h.symm)

/-- The descent `χ_(u t) = ε ζ^(u j) χ_u` iterated:
`χ_(u t^i) = ε^i ζ^(u j (1 + t + ⋯ + t^(i−1))) χ_u`. -/
theorem chi_mul_pow_eq {f : ZMod m → ℤ} {t : (ZMod m)ˣ} {ε : ℂ} {j : ℕ}
    (h : ∀ u : (ZMod m)ˣ, Descent.chi ((u : ZMod m) * (t : ZMod m)) f =
      ε * ZMod.stdAddChar ((u : ZMod m) * (j : ZMod m)) * Descent.chi u f) (u : (ZMod m)ˣ)
    (i : ℕ) :
    Descent.chi ((u : ZMod m) * (t : ZMod m) ^ i) f = ε ^ i *
      ZMod.stdAddChar ((u : ZMod m) * (j : ZMod m) * ∑ l ∈ Finset.range i, (t : ZMod m) ^ l) *
        Descent.chi u f := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := h (u * t ^ i)
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h1
    rw [pow_succ, ← mul_assoc, h1, ih, Finset.sum_range_succ, pow_succ]
    have hψ : (ZMod.stdAddChar ((u : ZMod m) * (t : ZMod m) ^ i * (j : ZMod m)) : ℂ) *
        ZMod.stdAddChar ((u : ZMod m) * (j : ZMod m) * ∑ l ∈ Finset.range i, (t : ZMod m) ^ l) =
        ZMod.stdAddChar ((u : ZMod m) * (j : ZMod m) *
          (∑ l ∈ Finset.range i, (t : ZMod m) ^ l + (t : ZMod m) ^ i)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [← hψ]
    ring

/-- On `ZMod p`, `p` an odd prime: if `t ≠ 1` has odd order `r` and every prime `q ∣ n` is `p` or
has `t = q^e`, a translate of `f` is fixed by `x ↦ t x`. -/
theorem exists_translate_fixed_of_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {f : ZMod p → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) {t : ZMod p}
    (ht1 : t ≠ 1) {r : ℕ} (hr : t ^ r = 1) (hro : Odd r)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → q = p ∨ ∃ e : ℕ, t = (q : ZMod p) ^ e) :
    ∃ b : ZMod p, ∀ h, f (t * h + b) = f (h + b) := by
  classical
  have hm : 1 < p := hp.out.one_lt
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hro.pos.ne'] at hr
    exact zero_ne_one hr
  set tu : (ZMod p)ˣ := Units.mk0 t ht0 with htu
  have htu' : (tu : ZMod p) = t := rfl
  obtain ⟨ε, j, hε, hchi⟩ := KroneckerDescent.exists_chi_mul_eq hm hn hf tu fun q hq' hqn => by
    rcases hq q hq' hqn with rfl | ⟨e, he⟩
    · refine ⟨1, 0, by rw [pow_one], ?_⟩
      rw [pow_one, Nat.div_self (by omega)]
      exact Nat.modEq_one
    · refine ⟨0, e, by rw [pow_zero]; exact one_dvd p, ?_⟩
      rw [pow_zero, Nat.div_one]
      refine (ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_
      rw [ZMod.natCast_zmod_val, htu', he, Nat.cast_pow]
  -- `ε = 1`: iterate `r` times at `u = 1`
  have hS : ∑ l ∈ Finset.range r, t ^ l = 0 := by
    have hg := geom_sum_mul t r
    rw [hr, sub_self] at hg
    exact (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 ht1)
  have hεr : ε ^ r = 1 := by
    have h := chi_mul_pow_eq hchi 1 r
    rw [htu', hr, Units.val_one, one_mul, hS, mul_zero, AddChar.map_zero_eq_one, mul_one] at h
    have h0 := chi_ne_zero hm hn hf 1
    rw [Units.val_one] at h0
    have h2 : (ε ^ r - 1) * Descent.chi 1 f = 0 := by linear_combination -h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h0)
  have hε1 : ε = 1 := by
    rcases hε with h | h
    · exact h
    · rw [h, hro.neg_one_pow] at hεr
      norm_num at hεr
  -- the translate by `b = j / (t − 1)`
  set b : ZMod p := (j : ZMod p) * (t - 1)⁻¹ with hb
  have hbt : (j : ZMod p) = b * (t - 1) := by
    rw [hb, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 ht1), mul_one]
  set f' : ZMod p → ℤ := fun h => f (h + b) with hf'
  have hfix : ∀ u : (ZMod p)ˣ, Descent.chi ((u : ZMod p) * t) f' = Descent.chi u f' := by
    intro u
    rw [hf', chi_translate, chi_translate, ← htu', hchi u, hε1, one_mul, ← mul_assoc,
      ← AddChar.map_add_eq_mul, htu', hbt]
    congr 2
    ring
  have hall : ∀ u : ZMod p, Descent.chi u (fun h => f' (t * h)) = Descent.chi u f' := by
    intro u
    rw [show (fun h => f' (t * h)) = fun h => f' ((tu : ZMod p) * h) from rfl, chi_comp_mul]
    by_cases hu : u = 0
    · rw [hu, zero_mul]
    · have h := hfix (Units.mk0 u hu * tu⁻¹)
      have hinv : ((tu⁻¹ : (ZMod p)ˣ) : ZMod p) * t = 1 := by rw [← htu']; exact Units.inv_mul tu
      rw [Units.val_mul, Units.val_mk0, mul_assoc, hinv, mul_one] at h
      exact h.symm
  refine ⟨b, fun h => ?_⟩
  have h1 := sum_chi_mul_stdAddChar (fun h => f' (t * h)) h
  have h2 := sum_chi_mul_stdAddChar f' h
  simp only [hall] at h1
  rw [h1] at h2
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  exact_mod_cast mul_left_cancel₀ hp0 h2

end KroneckerDescent

/-! ## For an SDS, and the rows -/

/-- C10 on a ramified prime quotient: an SDS with `φ : G →+ ZMod p` onto (fibres `c`), `p` an odd
prime, `n = k − λ > 0`, and `t ≠ 1` of odd order with every prime `q ∣ n` equal to `p` or `t = q^e`,
has a translate of its coset sums fixed by `x ↦ t x`. -/
theorem IsSDS.exists_translate_fixed_of_prime {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}
    {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) {p c : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (φ : G →+ ZMod p) (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * p)
    (hn : 0 < (k : ℤ) - lam) {t : ZMod p} (ht1 : t ≠ 1) {r : ℕ} (hr : t ^ r = 1) (hro : Odd r)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam → q = p ∨ ∃ e : ℕ, t = (q : ZMod p) ^ e) :
    ∃ b : ZMod p, ∀ h, contract φ D (t * h + b) = contract φ D (h + b) := by
  have hcardH : Fintype.card G = c * Fintype.card (ZMod p) := by rw [ZMod.card]; exact hcard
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
  exact KroneckerDescent.exists_translate_fixed_of_prime hp2 (by omega) hA ht1 hr hro
    fun q hq' hqn => hq q hq' (by rw [← hnZ]; exact_mod_cast hqn)

/-- A row `Grp ms`, `k`, `λ` with a prime quotient `ZMod M` (`linMap` by the form `A`, `P` a
preimage of `1`, fibres of size `c`): `M` an odd prime, `n = k − λ > 0`, `t ≢ 1 (mod M)` with
`t^r ≡ 1`, `r` odd, every prime `q ∣ n` equal to `M` or `t ≡ q^e (mod M)`; and C1
(`s² = k + λ (v − 1)`). All by trial division, for `decide +kernel`. -/
def RCosetRow (ms A P : List ℕ) (M c k : ℕ) (lam : ℤ) (t r : ℕ) (s : ℤ) : Prop :=
  MapOk ms [M] [A] ∧ SurjCert ms [M] [A] [P] ∧ ms.prod = c * M ∧ IsPrimeTD M ∧ M ≠ 2 ∧
    0 < (k : ℤ) - lam ∧ t % M ≠ 1 ∧ t ^ r % M = 1 ∧ r % 2 = 1 ∧
    (∀ q ∈ List.range (((k : ℤ) - lam).toNat + 1), ((k : ℤ) - lam).toNat % q = 0 →
      IsPrimeTD q → q = M ∨ ∃ e ∈ List.range M, t % M = q ^ e % M) ∧
    s * s = k + lam * ((ms.prod : ℤ) - 1)

instance (ms A P : List ℕ) (M c k : ℕ) (lam : ℤ) (t r : ℕ) (s : ℤ) :
    Decidable (RCosetRow ms A P M c k lam t r s) := by
  unfold RCosetRow; infer_instance

/-- A row meeting `RCosetRow` whose coset search on `ZMod M` holds has no SDS: Kronecker descent
fixes a translate of the coset sums by `x ↦ t x` (`IsSDS.exists_translate_fixed_of_prime`), its
sum is `±s` (C1), and negating turns `−s` into `s`. -/
theorem not_hasSDS_of_rcosetRow {ms A P : List ℕ} {M c k : ℕ} {lam : ℤ} {t r : ℕ} {s : ℤ}
    (h : RCosetRow ms A P M c k lam t r s) (hs : cosetSearch [M] c k lam t s = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hmap, hsurj, hprod, hM, hM2, hn, ht1, htr, hr, hq, hss⟩ := h
  obtain ⟨hds, hchk⟩ := onGrp_spec hs
  have hMp := hM.prime
  have : Fact M.Prime := ⟨hMp⟩
  have hM1 : 1 < M := hMp.one_lt
  let φ : Grp ms →+ ZMod M := linMap ms [M] [A] hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcard : Fintype.card (Grp ms) = c * M := by rw [Grp.card_eq, hprod]
  have hcardH : Fintype.card (Grp ms) = c * Fintype.card (ZMod M) := by rw [ZMod.card]; exact hcard
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
  have hmod1 : (1 : ℕ) % M = 1 := Nat.mod_eq_of_lt hM1
  have ht1' : (t : ZMod M) ≠ 1 := fun h1 => ht1 (by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff'] at h1
    rwa [hmod1] at h1)
  have htr' : (t : ZMod M) ^ r = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hmod1]
    exact htr
  have hro : Odd r := Nat.odd_iff.2 hr
  obtain ⟨b, hb⟩ := hD.exists_translate_fixed_of_prime hM2 φ hφ hcard hn ht1' htr' hro
    fun q hq' hqn => by
      rw [hnz, Int.natCast_dvd_natCast] at hqn
      rcases hq q (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hqn)))
        (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq') with h1 | ⟨e, -, he⟩
      · exact Or.inl h1
      · refine Or.inr ⟨e, ?_⟩
        rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
        exact he
  have hfib := card_fibre_eq hφ hcardH
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have := (Fintype.card_pos : 0 < Fintype.card (Grp ms))
      rw [hcard, h0, zero_mul] at this
      omega
    · exact h0
  set a := contract φ D
  have hdem : Demands c k lam a :=
    { bound := fun h => by
        have := abs_contract_le φ D h
        rwa [hfib] at this
      sq := by rw [hD.contract_sq φ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
      corr := fun g hg => by rw [hD.contract_autocorr φ g hg, hfib]
      abs := hD.sum_abs_contract_le φ
      parity := hD.sum_abs_contract_parity φ }
  have hmm : (k : ℤ) ≤ ∑ h, maxMarked c (a h) := by
    rw [← hD.sum_marked φ]
    refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
    have := marked_le_card φ D h
    rw [hfib] at this
    exact_mod_cast this
  -- the fixed translate `a'` and its sum `±s`
  let a' : ZMod M → ℤ := fun h => a (h + b)
  have hda : Demands c k lam a' := hdem.translate b
  have hma : (k : ℤ) ≤ ∑ h, maxMarked c (a' h) := by
    rw [Fintype.sum_equiv (Equiv.addRight b) (fun h => maxMarked c (a' h))
      (fun u => maxMarked c (a u)) fun _ => rfl]
    exact hmm
  have hta : ∀ x : ZMod M, a' (t • x) = a' x := fun x => by
    simp only [a', nsmul_eq_mul]
    exact hb x
  have hv : ((ms.prod : ℕ) : ℤ) = c * Fintype.card (ZMod M) := by
    rw [ZMod.card, hprod, Nat.cast_mul]
  have hH1 : 1 ≤ Fintype.card (ZMod M) := Fintype.card_pos
  have hsq : (∑ h, a' h) * (∑ h, a' h) = s * s := by
    rw [sum_mul_sum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    simp only [add_zero]
    rw [hda.sq, Finset.sum_congr rfl fun g hg => hda.corr g (Finset.ne_of_mem_erase hg),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hss,
      nsmul_eq_mul, Nat.cast_sub hH1, hv]
    push_cast
    ring
  have key : ∀ a' : ZMod M → ℤ, Demands c k lam a' → (k : ℤ) ≤ ∑ h, maxMarked c (a' h) →
      (∀ x : ZMod M, a' (t • x) = a' x) → ∑ h, a' h = s → False := fun a' h1 h2 h3 h4 =>
    @false_of_cosetCheck (ZMod M) _ _ (Grp.indexed [M] hds) _ _ _ _ _ hchk a' h1 h2 h3 h4
  rcases mul_self_eq_mul_self_iff.1 hsq with h1 | h1
  · exact key a' hda hma hta h1
  · have hna : ∀ x : ZMod M, -a' (t • x) = -a' x := fun x => by rw [hta]
    have hns : ∑ h, -a' h = s := by rw [Finset.sum_neg_distrib, h1, neg_neg]
    exact key (fun h => -a' h) hda.neg (by simpa only [maxMarked_neg] using hma) hna hns

end SignedDifferenceSets
