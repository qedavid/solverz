module

public import SignedDifferenceSets.RuleT

/-!
# Self-conjugate primes are exempt in Kronecker's step (R86, Angle 2, statement E)

`X = ∑ f(h) ζ^h` with `X X̄ = n` (`FieldDescent.mul_elt_neg_eq`). For a prime `P` over `q ∣ n`
with `q^e ≡ −1 (mod m / q^a)`, `q^a ∣ m`, complex conjugation `c` fixes `P`
(`FieldDescent.smul_eq_self_of_pow` for `c`), so `v_P(X) + v_P(X) = v_P(n)`
(`emultiplicity_add_self`); the same for `σ X`, as `σ X · c σ X = n`. Hence `v_P(σ X) = v_P(X)`
whether or not `σ` fixes `P`, ramified or not. Every prime `q ∣ n` then needs either Tan's
`t ≡ q^e` or this exemption (`smul_elt_eq_exempt`), and the chain to rule T follows with the
weaker hypothesis: `exists_chi_mul_eq_exempt`, `exists_shift_of_prime_exempt`,
`exists_channel_shift_exempt`, `lines_shift_exempt`, `not_hasSDS_sc_exempt` (copies of
`KroneckerDescent`, `ChannelMultiplier`, `RuleT` with `ExemptOK` for `TanOK`).
Credit: Miller 2025 (arXiv:2511.10231), Thm 7, states the dichotomy for difference sets.
-/

@[expose] public section

open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat Ideal ComplexConjugate
open scoped Pointwise

namespace SignedDifferenceSets

namespace KroneckerExempt

open FieldDescent

/-- `a + a = b + b` in `ℕ∞` forces `a = b`. -/
theorem eq_of_add_self_eq {a b : ℕ∞} (h : a + a = b + b) : a = b := by
  induction a using ENat.recTopCoe with
  | top =>
    induction b using ENat.recTopCoe with
    | top => rfl
    | coe b => exact absurd h (by simp [← Nat.cast_add])
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => exact absurd h (by simp [← Nat.cast_add])
    | coe b =>
      have : a + a = b + b := by exact_mod_cast h
      exact_mod_cast (by omega : a = b)

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem val_neg_one_eq (hm : 1 < m) : (-1 : ZMod m).val = m - 1 := by
  have h : (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
    rw [Nat.cast_sub hm.le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

section Field

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]

/-- `Y (c Y) = n` and `c • P = P` give `v_P(Y) + v_P(Y) = v_P(n)`. -/
theorem emultiplicity_add_self {n : ℕ} {Y : 𝓞 K} {c : Gal(K/ℚ)} (hY : Y * (c • Y) = n)
    (P : Ideal (𝓞 K)) [hPp : P.IsPrime] (hP0 : P ≠ ⊥) (hcP : c • P = P) :
    emultiplicity P (span {Y}) + emultiplicity P (span {Y}) =
      emultiplicity P (span {(n : 𝓞 K)}) := by
  have hprime : Prime P := Ideal.prime_of_isPrime hP0 hPp
  rw [← hY, ← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hprime]
  congr 1
  have hJ : Ideal.span {c • Y} = c • Ideal.span {Y} := by
    rw [Ideal.smul_closure, Set.smul_set_singleton]
  have h := emultiplicity_map_eq (MulSemiringAction.toRingEquiv Gal(K/ℚ) (Ideal (𝓞 K)) c)
    (a := P) (b := Ideal.span {Y})
  simp only [MulSemiringAction.toRingEquiv_apply_apply, hcP] at h
  rw [hJ, h]

/-- `FieldDescent.associated_of_forall_smul` with the multiplicities as the hypothesis. -/
theorem associated_of_forall_emultiplicity {n : ℕ} (hn : n ≠ 0) {Y Z : 𝓞 K}
    (hY : Y ∣ (n : 𝓞 K)) (hZ : Z ∣ (n : 𝓞 K))
    (hP : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → (n : 𝓞 K) ∈ P →
      emultiplicity P (span {Y}) = emultiplicity P (span {Z})) :
    Associated Y Z := by
  classical
  have hn' : (n : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hY0 : Y ≠ 0 := fun h => hn' (zero_dvd_iff.1 (h ▸ hY))
  have hZ0 : Z ≠ 0 := fun h => hn' (zero_dvd_iff.1 (h ▸ hZ))
  rw [← Ideal.span_singleton_eq_span_singleton]
  have hI : Ideal.span {Y} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJ : Ideal.span {Z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hmult : ∀ P : Ideal (𝓞 K), Irreducible P →
      emultiplicity P (Ideal.span {Y}) = emultiplicity P (Ideal.span {Z}) := by
    intro P hPi
    have hPp : P.IsPrime :=
      Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.1 hPi)
    have hP0 : P ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact hPi.ne_zero
    by_cases hnP : (n : 𝓞 K) ∈ P
    · exact hP P hPp hP0 hnP
    · have h1 : ¬ P ∣ Ideal.span {Y} := by
        rw [Ideal.dvd_span_singleton]
        exact fun h => hnP (P.mem_of_dvd hY h)
      have h2 : ¬ P ∣ Ideal.span {Z} := by
        rw [Ideal.dvd_span_singleton]
        exact fun h => hnP (P.mem_of_dvd hZ h)
      rw [emultiplicity_eq_zero.2 h1, emultiplicity_eq_zero.2 h2]
  have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {Y}) =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {Z}) := by
    refine Multiset.ext.2 fun P => ?_
    by_cases hP : Irreducible P
    · have h := hmult P hP
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hP hI,
        UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hP hJ,
        normalize_eq] at h
      exact_mod_cast h
    · rw [Multiset.count_eq_zero.2 fun h =>
          hP (UniqueFactorizationMonoid.irreducible_of_normalized_factor _ h),
        Multiset.count_eq_zero.2 fun h =>
          hP (UniqueFactorizationMonoid.irreducible_of_normalized_factor _ h)]
  rw [← Ideal.prod_normalizedFactors_eq_self hI, hfac, Ideal.prod_normalizedFactors_eq_self hJ]

/-- Complex conjugation `c ↦ −1` sends `X = ∑ f(h) ζ^h` to `X̄ = ∑ f(−h) ζ^h`. -/
theorem smul_elt_conj {c : Gal(K/ℚ)} (hc : (galEquivZMod m K c : ZMod m) = -1)
    (f : ZMod m → ℤ) : c • elt K f = elt K (fun h => f (-h)) := by
  have e : c • elt K f = ∑ h, (f h : 𝓞 K) * zetaChar m K (-h) := by
    rw [elt, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_mul', smul_zetaChar, hc, neg_one_mul]
    congr 1
    exact map_intCast (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) c) (f h)
  rw [e, elt]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ fun h => by simp

/-- **Statement E.** Kronecker descent where every prime `q ∣ n` has, for some `q^a ∣ m`, either
`t ≡ q^e` or `−1 ≡ q^e (mod m / q^a)`: `σ X = η X` with `η` a root of unity. -/
theorem smul_elt_eq_exempt (σ : Gal(K/ℚ)) {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hm : 1 < m)
    (hn : n ≠ 0) (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → ∃ a e : ℕ, q ^ a ∣ m ∧
      ((galEquivZMod m K σ : ZMod m).val ≡ q ^ e [MOD m / q ^ a] ∨
        m - 1 ≡ q ^ e [MOD m / q ^ a])) :
    ∃ η : 𝓞 K, η ^ (if Even m then m else 2 * m) = 1 ∧ σ • elt K f = η * elt K f := by
  classical
  set c : Gal(K/ℚ) := (galEquivZMod m K).symm (-1) with hcdef
  have hc : (galEquivZMod m K c : ZMod m) = -1 := by
    rw [hcdef, MulEquiv.apply_symm_apply, Units.val_neg, Units.val_one]
  have hXX := mul_elt_neg_eq (K := K) hm hf
  have hXc : elt K f * (c • elt K f) = (n : 𝓞 K) := by
    rw [smul_elt_conj hc, hXX, Int.cast_natCast]
  have hcomm : σ * c = c * σ :=
    (galEquivZMod m K).injective (by rw [map_mul, map_mul, mul_comm])
  have hσn : σ • (n : 𝓞 K) = n := map_natCast (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ) n
  have hZc : (σ • elt K f) * (c • σ • elt K f) = (n : 𝓞 K) := by
    rw [smul_smul, ← hcomm, ← smul_smul, ← smul_mul', hXc, hσn]
  have hXn : elt K f ∣ (n : 𝓞 K) := ⟨c • elt K f, hXc.symm⟩
  have hσX : σ • elt K f ∣ (n : 𝓞 K) := ⟨c • σ • elt K f, hZc.symm⟩
  have hX0 : elt K f ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hXc
    exact hn (by exact_mod_cast hXc.symm)
  have hassoc : Associated (elt K f) (σ • elt K f) := by
    refine associated_of_forall_emultiplicity hn hXn hσX fun P hPp hP0 hnP => ?_
    have hPm : P.IsMaximal := hPp.isMaximal hP0
    obtain ⟨q, hq', hqn, hqP⟩ := exists_prime_mem P hn hnP
    have : Fact q.Prime := ⟨hq'⟩
    obtain ⟨a, e, ha, he | he⟩ := hq q hq' hqn
    · have hσP : σ • P = P := smul_eq_self_of_pow (q := q) (a := a) (m'' := m / q ^ a) (e := e)
        (Nat.mul_div_cancel' ha).symm P hqP σ ((ZMod.natCast_eq_natCast_iff' _ _ _).2 he)
      have hJ : Ideal.span {σ • elt K f} = σ • Ideal.span {elt K f} := by
        rw [Ideal.smul_closure, Set.smul_set_singleton]
      have h := emultiplicity_map_eq (MulSemiringAction.toRingEquiv Gal(K/ℚ) (Ideal (𝓞 K)) σ)
        (a := P) (b := Ideal.span {elt K f})
      simp only [MulSemiringAction.toRingEquiv_apply_apply, hσP] at h
      rw [hJ, h]
    · have hval : (((galEquivZMod m K c : ZMod m).val : ℕ) : ZMod (m / q ^ a)) =
          ((q ^ e : ℕ) : ZMod (m / q ^ a)) := by
        rw [hc, val_neg_one_eq hm]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 he
      have hcP : c • P = P := smul_eq_self_of_pow (q := q) (a := a) (m'' := m / q ^ a) (e := e)
        (Nat.mul_div_cancel' ha).symm P hqP c hval
      exact eq_of_add_self_eq ((emultiplicity_add_self hXc P hP0 hcP).trans
        (emultiplicity_add_self hZc P hP0 hcP).symm)
  have hnorm : ∀ φ : K →+* ℂ,
      ‖φ ((elt K f : 𝓞 K) : K)‖ = ‖φ ((σ • elt K f : 𝓞 K) : K)‖ := by
    intro φ
    have h1 := norm_sq_elt (K := K) hm hf φ
    have h2 := norm_sq_elt (K := K) hm hf (φ.comp (σ : K →+* K))
    rw [coe_smul]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.trans h2.symm)
  exact exists_root_of_associated (m := m) hassoc hnorm hX0

end Field

/-- `KroneckerDescent.exists_chi_mul_eq` under statement E's hypothesis. -/
theorem exists_chi_mul_eq_exempt {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hm : 1 < m) (hn : n ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) (t : (ZMod m)ˣ)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → ∃ a e : ℕ, q ^ a ∣ m ∧
      ((t : ZMod m).val ≡ q ^ e [MOD m / q ^ a] ∨ m - 1 ≡ q ^ e [MOD m / q ^ a])) :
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
  obtain ⟨η, hη, hσX⟩ := smul_elt_eq_exempt (K := K) σ hm hn hf (by rw [hσ]; exact hq)
  obtain ⟨j, hj⟩ := eq_pow_or_eq_neg_pow (m := m) hη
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

section Channel

open ChannelMultiplier

variable {p : ℕ} [hp : Fact p.Prime]

/-- `ChannelMultiplier.exists_shift_of_prime` under statement E's hypothesis. -/
theorem exists_shift_of_prime_exempt {r : ℕ} (hm : m = p * r) (hr : r.Prime) (hpr : p ≠ r)
    {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0) (hnr : ¬ r ∣ n)
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ) (hT : (r : ZMod m) * T = r)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n → ∃ a e : ℕ, q ^ a ∣ m ∧
      ((T : ZMod m).val ≡ q ^ e [MOD m / q ^ a] ∨ m - 1 ≡ q ^ e [MOD m / q ^ a])) :
    ∃ g : ZMod m, (r : ZMod m) * g = 0 ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + r) = C x) ∧
      ∀ x, F (T * x) = F (x - g) + C x := by
  classical
  have hpw : Nat.Coprime p r := (Nat.coprime_primes hp.out hr).2 hpr
  have hnw : Nat.Coprime n r := ((Nat.Prime.coprime_iff_not_dvd hr).2 hnr).symm
  have hm1 : 1 < m := by rw [hm]; nlinarith [hp.out.two_le, hr.two_le]
  obtain ⟨ε, j, hε, hchi⟩ := exists_chi_mul_eq_exempt hm1 hn hF T hq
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

end Channel

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- `IsSDS.exists_channel_shift` (C77) under statement E's hypothesis. -/
theorem exists_channel_shift_exempt (hD : IsSDS k lam D) {p r c m : ℕ} [Fact p.Prime]
    [NeZero m] (hm : m = p * r) (hr : r.Prime) (hpr : p ≠ r) (φ : G →+ ZMod m)
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * m) (hn : 0 < (k : ℤ) - lam)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (T : (ZMod m)ˣ) (hT : (r : ZMod m) * T = r)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam → ∃ a e : ℕ, q ^ a ∣ m ∧
      ((T : ZMod m).val ≡ q ^ e [MOD m / q ^ a] ∨ m - 1 ≡ q ^ e [MOD m / q ^ a])) :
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
  refine exists_shift_of_prime_exempt hm hr hpr (by omega) (fun h => hnr ?_) hA T hT
    fun q hq' hqn => hq q hq' (by rw [← hnZ]; exact_mod_cast hqn)
  rw [← hnZ]; exact_mod_cast h

/-! ### Rule T with exempt primes -/

/-- Statement E's hypothesis by trial division: every prime `q ∣ n` has, for some `q^a ∣ m`,
`t ≡ q^e` or `−1 ≡ q^e (mod m / q^a)`. -/
def ExemptOK (m t n : ℕ) : Prop :=
  ∀ q ∈ List.range (n + 1), n % q = 0 → IsPrimeTD q →
    ∃ a ∈ List.range 3, ∃ e ∈ List.range m, q ^ a ∣ m ∧
      (t % m % (m / q ^ a) = q ^ e % (m / q ^ a) ∨ (m - 1) % (m / q ^ a) = q ^ e % (m / q ^ a))

instance (m t n : ℕ) : Decidable (ExemptOK m t n) := by unfold ExemptOK; infer_instance

theorem ExemptOK.spec {m t n : ℕ} (h : ExemptOK m t n) (hn : 0 < n) {q : ℕ} (hq : q.Prime)
    (hqn : q ∣ n) : ∃ a e : ℕ, q ^ a ∣ m ∧
      (t % m ≡ q ^ e [MOD m / q ^ a] ∨ m - 1 ≡ q ^ e [MOD m / q ^ a]) := by
  obtain ⟨a, -, e, -, h1, h2⟩ := h q (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn hqn)))
    (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq)
  exact ⟨a, e, h1, h2⟩

section Rule

open RuleT Tomography CosetOwnership

variable {p r : ℕ} [hp : Fact p.Prime] [NeZero r]

/-- `RuleT.lines_shift` under statement E's hypothesis. -/
theorem lines_shift_exempt {D : (ZMod p × ZMod p) × ZMod r → SignType}
    (hD : IsSDS k lam D) (hr : r.Prime) (hpr : p ≠ r) (hn : 0 < (k : ℤ) - lam)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (t : ℕ) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam → ∃ a e : ℕ, q ^ a ∣ p * r ∧
      (t % (p * r) ≡ q ^ e [MOD (p * r) / q ^ a] ∨ p * r - 1 ≡ q ^ e [MOD (p * r) / q ^ a])) :
    ∃ g' : ZMod r, ∀ w a, lines D 0 ((t : ZMod r) * w) a - lines D 0 ((t : ZMod r) * w) 0 =
      lines D 0 (w - g') a - lines D 0 (w - g') 0 := by
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp.out hr).2 hpr
  have : NeZero (p * r) := ⟨Nat.mul_ne_zero hp.out.ne_zero hr.ne_zero⟩
  set e := ZMod.chineseRemainder hcop with hedef
  set T := ZMod.unitOfCoprime t ht
  have hTv : (T : ZMod (p * r)) = t := ZMod.coe_unitOfCoprime t ht
  have hsurj : Function.Surjective (psi hcop) := fun x => by
    obtain ⟨y, hy⟩ := dir_surjective (p := p) (W := ZMod r) 0 (e x)
    refine ⟨y, ?_⟩
    simp only [psi, AddMonoidHom.coe_comp, Function.comp_apply, hy]
    exact e.symm_apply_apply x
  have hcard : Fintype.card ((ZMod p × ZMod p) × ZMod r) = p * (p * r) := by
    simp only [Fintype.card_prod, ZMod.card]; ring
  obtain ⟨g, hg, C, hC, hsh⟩ := exists_channel_shift_exempt hD (p := p) (r := r) (c := p)
    (m := p * r) rfl hr hpr (psi hcop) hsurj hcard hn hnr T (by rw [hTv]; exact hT)
    fun q hq' hqn => by
      obtain ⟨a, e', h1, h2⟩ := hq q hq' hqn
      exact ⟨a, e', h1, h2.imp_left fun h => by rw [hTv, ZMod.val_natCast]; exact h⟩
  have hdiff := ChannelMultiplier.sub_eq_of_shift (w := r) (by rw [hTv]; exact hT) hC hsh
  have hnat : ∀ n : ℕ, e (n : ZMod (p * r)) = ((n : ZMod p), (n : ZMod r)) := fun n => by
    rw [map_natCast]; rfl
  have her : e (r : ZMod (p * r)) = ((r : ZMod p), 0) := by rw [hnat, ZMod.natCast_self]
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpr ((Nat.prime_dvd_prime_iff_eq hp.out hr).1 h)
  have ht1 : (t : ZMod p) = 1 := by
    have := congrArg (fun z => (e z).1) hT
    simp only [map_mul, Prod.fst_mul, her, hnat] at this
    exact mul_left_cancel₀ hr0 (this.trans (mul_one _).symm)
  have hg1 : (e g).1 = 0 := by
    have := congrArg (fun z => (e z).1) hg
    simp only [map_mul, Prod.fst_mul, her, map_zero, Prod.fst_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hr0
  refine ⟨(e g).2, fun w a => ?_⟩
  set i : ℕ := (a * (r : ZMod p)⁻¹).val
  have hi : (i : ZMod p) * r = a := by
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  set x := e.symm (0, w)
  have ex : e x = (0, w) := e.apply_symm_apply _
  have h := hdiff x i
  rw [contract_psi, contract_psi, contract_psi, contract_psi] at h
  have e1 : e ((T : ZMod (p * r)) * x + i * r) = (a, (t : ZMod r) * w) := by
    rw [map_add, map_mul, map_mul, hTv, hnat, hnat, ex, her]
    ext <;> simp [ht1, hi]
  have e2 : e ((T : ZMod (p * r)) * x) = (0, (t : ZMod r) * w) := by
    rw [map_mul, hTv, hnat, ex]
    ext <;> simp
  have e3 : e (x - g + i * r) = (a, w - (e g).2) := by
    rw [map_add, map_sub, map_mul, hnat, ex, her]
    ext <;> simp [hg1, hi]
  have e4 : e (x - g) = (0, w - (e g).2) := by
    rw [map_sub, ex]
    ext <;> simp [hg1]
  rw [e1, e2, e3, e4] at h
  exact h

/-- `RuleT.not_hasSDS_core` with `ExemptOK` for `TanOK`. -/
theorem not_hasSDS_core_exempt {n' q M B t : ℕ} {reps lab : List ℕ} (hr : r.Prime)
    (hpr : p ≠ r) (hn : (k : ℤ) - lam = p ^ 2 * n') (hn' : 0 < n')
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r) (htan : ExemptOK (p * r) t (p ^ 2 * n'))
    (ht1 : (t : ZMod r) ≠ 1) (hq0 : 0 < q) (hqB : q * B = 2 * p) (hM : q ^ 2 * M = p ^ 2 * n')
    (hcong : ∀ D : (ZMod p × ZMod p) × ZMod r → SignType, IsSDS k lam D →
      ∀ w a, (q : ℤ) ∣ lines D 0 w a - lines D 0 w 0)
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) :
    ¬ HasSDS ((ZMod p × ZMod p) × ZMod r) k lam := by
  rintro ⟨D, hD⟩
  have hp0 : 0 < p := hp.out.pos
  have hnpos : 0 < (k : ℤ) - lam := by rw [hn]; positivity
  obtain ⟨g', hg'⟩ := lines_shift_exempt hD hr hpr hnpos hnr t ht hT fun q hq' hqn => by
    have hqn' : q ∣ p ^ 2 * n' := by
      rw [hn] at hqn
      exact_mod_cast hqn
    exact htan.spec (by positivity) hq' hqn'
  have hA : ∀ g s, ∑ w, corr (lines D 0 w) (lines D 0 (w + g)) s =
      (if g = 0 ∧ s = 0 then ((p : ℤ) ^ 2 * n') else 0) + lam * p := by
    intro g s
    have hsum : ∑ w, corr (lines D 0 w) (lines D 0 (w + g)) s = ∑ h : ZMod p × ZMod r,
        contract (dir p (ZMod r) 0) D h * contract (dir p (ZMod r) 0) D (h + (s, g)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    rw [hsum]
    by_cases h0 : g = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h0
      have := hD.contract_sq (dir p (ZMod r) 0)
      rw [card_fibre_dir] at this
      simp only [Prod.mk_zero_zero, add_zero, this, and_self, ↓reduceIte]
      rw [Nat.cast_sub hp.out.one_le]
      push_cast
      linear_combination hn
    · rw [hD.contract_autocorr _ _ (fun h => h0 ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩),
        card_fibre_dir]
      simp only [h0, ↓reduceIte]
      ring
  exact false_of_shift hr (lines D 0) hq0 hqB (N := (p : ℤ) ^ 2 * n') (μ := lam * p)
    (by exact_mod_cast hM) (abs_lines_le D 0) (hcong D hD) hA ht1 g' hg' hlab hs

/-- `RuleT.not_hasSDS_sc` (Ma's step, `q = p`, `B = 2`) with `ExemptOK` for `TanOK`. -/
theorem not_hasSDS_sc_exempt {n' i M t : ℕ} {reps lab : List ℕ} (hr : r.Prime)
    (hpr : p ≠ r) (hn : (k : ℤ) - lam = p ^ 2 * n') (hn' : 0 < n')
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r) (htan : ExemptOK (p * r) t (p ^ 2 * n'))
    (ht1 : (t : ZMod r) ≠ 1) (hi : 0 < i) (hc : ∀ x : ZMod r, p ^ i • x = -x)
    (hcert : CycloFacts p 1) (hM : M = n') (hlab : LabOK r t reps lab)
    (hs : SearchOK p r M 2 reps lab) :
    ¬ HasSDS ((ZMod p × ZMod p) × ZMod r) k lam :=
  not_hasSDS_core_exempt hr hpr hn hn' hnr ht hT htan ht1 hp.out.pos (by ring) (by rw [hM])
    (fun D hD w a => lines_congr hD ⟨n', hn⟩ hi hc hcert 0 w a) hlab hs

end Rule

end KroneckerExempt

end SignedDifferenceSets
