module

public import SignedDifferenceSets.ChannelMultiplier

/-!
# The channel multiplier at channel order `p^(b+1)`, any cyclic `V` (Tan 2018 Thm 3.4)

C77 (`ChannelMultiplier.lean`) at order `q = p^(b+1)` and composite `V = ZMod w`. On `ZMod m`,
`m = p s`, `s = p^b w`, functions modulo `s`-periodic ones are `ℤ[ζ_q][ZMod w]`, so
`F : ZMod m → ℤ` (a contraction of an SDS) has the channel `X = ∑_j F(j, ·) ζ_q^j`.

* `dvd_sub_of_isIntegral_pow`, `dvd_sub_of_channel_pow` (step 1 at order `q`, `ℤ[ζ_q]` integrally
  closed): `n ∣ W(x + s) − W(x)`; only `gcd(n, w) = 1` is needed (`p ∣ n` allowed, as in Tan).
* `exists_shift_of_channel_pow`: any unit `T` with the channel hypothesis gives
  `F (T x) = ε F (x − k) + C x`, `ε = ±1`, `C` `s`-periodic, i.e. `X^(T) = ± ζ_q^e [g] X` with
  `T` acting on `ζ_q` as well (at order 4 with `T ≡ 3 mod 4` the unit can be `i^e`).
* `exists_shift_of_channel_pow_of_mul_eq`: for `T ≡ 1 (mod q)` (`w T = w`), `gcd(p, w) = 1`,
  `ε = 1` and `w g = 0`: `X^(T) = [g] X`.
* `exists_isIntegral_of_kronecker`: the channel hypothesis at every `u ≠ 0` from the Kronecker
  condition on any `ZMod m`, by contracting onto `ZMod (m / gcd(u, m))` (`fibreSum`,
  `chi_fibreSum`, `hq_unitsMap`) and `KroneckerDescent.exists_chi_mul_eq` there.
* `IsSDS.exists_channel_twist`, `IsSDS.exists_channel_shift_pow` for SDS contractions, and the
  decidable row forms `TwistProfile`, `ShiftProfilePow` (`IsSDS.twistProfile`,
  `IsSDS.shiftProfilePow`).
-/

@[expose] public section

open Polynomial Finset

namespace SignedDifferenceSets.ChannelMultiplier

/-- If `(∑_(l<q) c_l ω^l) / n` is an algebraic integer, `ω` a primitive `q`-th root of unity,
`q = p^(b+1)`, then `n ∣ c_(p^b) − c_0`: `ℤ[ω]` is integrally closed. -/
theorem dvd_sub_of_isIntegral_pow {p b : ℕ} [hp : Fact p.Prime] {ω : ℂ}
    (hω : IsPrimitiveRoot ω (p ^ (b + 1))) (c : ℕ → ℤ) {n : ℤ} (hn : n ≠ 0)
    (hint : IsIntegral ℤ ((∑ l ∈ range (p ^ (b + 1)), (c l : ℂ) * ω ^ l) / n)) :
    n ∣ c (p ^ b) - c 0 := by
  classical
  have hpos : 0 < p ^ (b + 1) := pow_pos hp.out.pos _
  have : NeZero ((p ^ (b + 1) : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 hpos.ne'⟩
  have : IsCyclotomicExtension {p ^ (b + 1)} ℚ (CyclotomicField (p ^ (b + 1)) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p ^ (b + 1)) ℚ
  set K := CyclotomicField (p ^ (b + 1)) ℚ
  have hζ := IsCyclotomicExtension.zeta_spec (p ^ (b + 1)) ℚ K
  set ζ := IsCyclotomicExtension.zeta (p ^ (b + 1)) ℚ K
  set ψ : K →ₐ[ℚ] ℂ := (hζ.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat hpos)).symm
    ⟨ω, (mem_primitiveRoots hpos).2 hω⟩ with hψdef
  have hψ : ψ ζ = ω := by
    rw [← hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ (cyclotomic.irreducible_rat hpos), hψdef,
      Equiv.apply_symm_apply]
  set γK : K := (∑ l ∈ range (p ^ (b + 1)), (c l : K) * ζ ^ l) / n
  have hγ : ψ γK = (∑ l ∈ range (p ^ (b + 1)), (c l : ℂ) * ω ^ l) / n := by
    have hz (z : ℤ) : ψ (z : K) = (z : ℂ) := map_intCast ψ z
    simp only [γK, map_div₀, map_sum, map_mul, map_pow, hz, hψ]
  have hintK : IsIntegral ℤ γK := by
    rw [← isIntegral_algHom_iff (ψ.restrictScalars ℤ) ψ.toRingHom.injective]
    change IsIntegral ℤ (ψ γK)
    rw [hγ]
    exact hint
  have hcl := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ
  obtain ⟨y, hy⟩ := hcl.isIntegral_iff.1 hintK
  obtain ⟨P, hP⟩ : ∃ P : ℤ[X], aeval ζ P = (y : K) := by
    have hy2 : (y : K) ∈ (aeval ζ : ℤ[X] →ₐ[ℤ] K).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
    exact (AlgHom.mem_range _).1 hy2
  have hPγ : aeval ζ P = γK := by rw [hP]; exact hy
  have hmon : (X ^ (p ^ (b + 1)) - C 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 hpos.ne'
  set P' := P %ₘ (X ^ (p ^ (b + 1)) - C 1) with hP'def
  have hP'ω : aeval ω P' = (∑ l ∈ range (p ^ (b + 1)), (c l : ℂ) * ω ^ l) / n := by
    rw [hP'def, aeval_modByMonic_eq_self_of_root (by simp [hω.pow_eq_one]), ← hγ, ← hPγ, ← hψ]
    exact aeval_algHom_apply (ψ.restrictScalars ℤ) ζ P
  have hdegP' : P'.natDegree < p ^ (b + 1) := by
    have h1 := natDegree_modByMonic_lt P hmon (by
      intro h
      have := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at this
      exact hpos.ne' this)
    rwa [natDegree_X_pow_sub_C] at h1
  set S : ℤ[X] := ∑ l ∈ range (p ^ (b + 1)), C (c l) * X ^ l with hSdef
  set R : ℤ[X] := C n * P' - S with hRdef
  have hR : aeval ω R = 0 := by
    have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hS : aeval ω S = ∑ l ∈ range (p ^ (b + 1)), (c l : ℂ) * ω ^ l := by
      simp [hSdef, map_sum]
    rw [hRdef, map_sub, map_mul, aeval_C, hP'ω, hS, algebraMap_int_eq, eq_intCast,
      mul_div_cancel₀ _ hn', sub_self]
  have hdvd : cyclotomic (p ^ (b + 1)) ℤ ∣ R := by
    rw [cyclotomic_eq_minpoly hω hpos]
    exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral hpos) hR
  obtain ⟨Q, hQ⟩ := hdvd
  have hdegS : S.natDegree < p ^ (b + 1) := by
    rw [hSdef]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p ^ (b + 1) - 1)
      fun i hi => ?_) ?_
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hi; omega)
    · omega
  have hdegR : R.natDegree < p ^ (b + 1) :=
    lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) hdegP') hdegS)
  have hΦ0 : cyclotomic (p ^ (b + 1)) ℤ ≠ 0 := cyclotomic_ne_zero _ ℤ
  have hsplit : p ^ (b + 1) = p ^ b * (p - 1) + p ^ b := by
    have h1 := hp.out.one_le
    rw [pow_succ]
    zify [h1]
    ring
  have hblt : p ^ b < p ^ (b + 1) := Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self b)
  have hQb : Q.coeff (p ^ b) = 0 := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, coeff_zero]
    refine coeff_eq_zero_of_natDegree_lt ?_
    have h := natDegree_mul hΦ0 hQ0
    rw [← hQ, natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out] at h
    omega
  have hgeom : (X ^ (p ^ b) - 1 : ℤ[X]) * cyclotomic (p ^ (b + 1)) ℤ =
      X ^ (p ^ (b + 1)) - 1 := by
    rw [cyclotomic_prime_pow_eq_geom_sum hp.out, mul_comm, geom_sum_mul, ← pow_mul, ← pow_succ]
  have hkey : (X ^ (p ^ b) - 1 : ℤ[X]) * R = (X ^ (p ^ (b + 1)) - 1) * Q := by
    rw [hQ, ← mul_assoc, hgeom]
  have hc := congrArg (fun P => P.coeff (p ^ b)) hkey
  have hnle : ¬ p ^ (b + 1) ≤ p ^ b := Nat.not_le.2 hblt
  simp only [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
    hnle, ite_false, hQb, sub_zero] at hc
  have hRj (j : ℕ) (hj : j < p ^ (b + 1)) : R.coeff j = n * P'.coeff j - c j := by
    rw [hRdef, coeff_sub, coeff_C_mul, hSdef, finsetSum_coeff]
    simp [hj]
  have h0 := hRj 0 hpos
  have hb := hRj (p ^ b) hblt
  exact ⟨P'.coeff (p ^ b) - P'.coeff 0, by linarith⟩

section Cyclic

open ComplexConjugate

variable {m : ℕ} [NeZero m] {p w : ℕ} [hp : Fact p.Prime]

/-- Step 1 at order `q = p^(b+1)`, `m = q w`: if `χ_u(W)` is `n` times an algebraic integer at
every `u` with `w u = w` and `gcd(n, w) = 1`, then `n ∣ W(x + s) − W(x)`, `s = p^b w`. -/
theorem dvd_sub_of_channel_pow {b s : ℕ} (hm : m = p ^ (b + 1) * w) (hs : s = p ^ b * w)
    {n : ℕ} (hn : n ≠ 0) (hnw : Nat.Coprime n w) {W : ZMod m → ℤ}
    (hW : ∀ u : ZMod m, (w : ZMod m) * u = w →
      ∃ η : ℂ, IsIntegral ℤ η ∧ Descent.chi u W = n * η)
    (x : ZMod m) : (n : ℤ) ∣ W (x + s) - W x := by
  classical
  have hqpos : 0 < p ^ (b + 1) := pow_pos hp.out.pos _
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  set ω : ℂ := ZMod.stdAddChar ((w : ℕ) : ZMod m) with hωdef
  have hω := isPrimitiveRoot_stdAddChar_w (p := p ^ (b + 1)) hm
  set β : ℂ := ∑ j ∈ range (p ^ (b + 1)), (W (x + ((w * j : ℕ) : ZMod m)) : ℂ) * ω ^ j with hβ
  choose! η hηi hη using hW
  set Γ : ℂ := ∑ u, (if (w : ZMod m) * u = w then η u * ZMod.stdAddChar (-(u * x)) else 0)
    with hΓ
  have hkey : (w : ℂ) * β = n * Γ := by
    have h1 : (n : ℂ) * Γ = ∑ u, (if (w : ZMod m) * u = w then
        Descent.chi u W * ZMod.stdAddChar (-(u * x)) else 0) := by
      rw [hΓ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rw [hη u hu]; ring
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
          (if ((p ^ (b + 1) : ℕ) : ZMod m) * (y - x) = 0 then (w : ℂ) else 0) := by
      intro y
      rw [← InertiaDescent.sum_stdAddChar_filter hm hqpos hw (y - x), Finset.mul_sum]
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
        (if ((p ^ (b + 1) : ℕ) : ZMod m) * (y - x) = 0 then (w : ℂ) else 0)) =
        (w : ℂ) * ∑ z, (if ((p ^ (b + 1) : ℕ) : ZMod m) * z = 0 then
          (W (x + z) : ℂ) * ZMod.stdAddChar z else 0) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
      simp only [Equiv.subRight_apply, add_sub_cancel]
      split_ifs <;> ring
    rw [h4, sum_filter_mul_eq_zero hm hqpos hw, hβ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hωdef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, mul_comm (j : ZMod m)]
  obtain ⟨a, b', hab⟩ := Nat.isCoprime_iff_coprime.2 hnw
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hβint : IsIntegral ℤ β := by
    refine IsIntegral.sum _ fun j _ => IsIntegral.mul ?_ ((isIntegral_stdAddChar _).pow _)
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := W (x + ((w * j : ℕ) : ZMod m)))
  have hΓint : IsIntegral ℤ Γ := by
    refine IsIntegral.sum _ fun u _ => ?_
    split_ifs with hu
    · exact (hηi u hu).mul (isIntegral_stdAddChar _)
    · exact isIntegral_zero
  have hab' : (a : ℂ) * n + (b' : ℂ) * w = 1 := by exact_mod_cast hab
  have hdiv : β / n = (a : ℂ) * β + (b' : ℂ) * Γ := by
    rw [div_eq_iff hn']
    linear_combination (-β) * hab' + (b' : ℂ) * hkey
  have hint : IsIntegral ℤ ((∑ l ∈ range (p ^ (b + 1)),
      ((fun j => W (x + ((w * j : ℕ) : ZMod m))) l : ℂ) * ω ^ l) / ((n : ℤ) : ℂ)) := by
    rw [Int.cast_natCast, ← hβ, hdiv]
    have := ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := a)).mul hβint).add
      ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := b')).mul hΓint)
    simpa using this
  have h := dvd_sub_of_isIntegral_pow hω _ (Int.natCast_ne_zero.2 hn) hint
  subst hs
  simpa [mul_comm] using h

/-- **The channel multiplier at order `q = p^(b+1)` (Tan 2018 Thm 3.4, channel form).** On
`ZMod m`, `m = p s`, `s = p^b w`, let `F` have autocorrelation `n [g = 0] + μ`, `gcd(n, w) = 1`
(`p ∣ n` allowed), and let `T` be any unit with `χ_u(F(T ·)) · conj χ_u(F) = n η_u`, `η_u` an
algebraic integer, at every channel character `u` (`s u ≠ 0`). Then
`F (T x) = ε F (x − k) + C x`, `ε = ±1`, `C` `s`-periodic: the channel
`X ∈ ℤ[ζ_q][ZMod w]` has `X^(T) = ± ζ_q^e [g] X` (`T` acting on `ζ_q` too, `k = (e, g)`). -/
theorem exists_shift_of_channel_pow {b s : ℕ} (hm : m = p * s) (hs : s = p ^ b * w)
    {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0) (hnw : Nat.Coprime n w)
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ)
    (hrel : ∀ u : ZMod m, (s : ZMod m) * u ≠ 0 → ∃ η : ℂ, IsIntegral ℤ η ∧
      Descent.chi u (fun x => F (T * x)) * conj (Descent.chi u F) = n * η) :
    ∃ (k : ZMod m) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + s) = C x) ∧
      ∀ x, F (T * x) = ε * F (x - k) + C x := by
  classical
  have hm' : m = p ^ (b + 1) * w := by rw [hm, hs, pow_succ]; ring
  have hs0 : (s : ZMod m) ≠ 0 := by
    have hspos : 0 < s := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [hm, h, mul_zero])
    rw [Ne, ZMod.natCast_eq_zero_iff, hm]
    intro h
    have := Nat.le_of_dvd hspos h
    nlinarith [hp.out.two_le]
  set G : ZMod m → ℤ := fun x => F (T * x) with hGdef
  set W := cross G F with hWdef
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu0 (u : ZMod m) (hu : (s : ZMod m) * u ≠ 0) : u ≠ 0 := fun h => hu (by rw [h, mul_zero])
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
  have hsw : (s : ZMod m) = (p : ZMod m) ^ b * w := by rw [hs]; push_cast; ring
  have hdvd := dvd_sub_of_channel_pow (p := p) hm' hs hn hnw (W := W) fun u hu => by
    have hsu : (s : ZMod m) * u ≠ 0 := by
      rw [hsw, mul_assoc, hu, ← hsw]; exact hs0
    obtain ⟨η, hη, he⟩ := hrel u hsu
    exact ⟨η, hη, by rw [hWdef, chi_cross]; exact he⟩
  have hnorm (u : ZMod m) (hu : (s : ZMod m) * u ≠ 0) :
      Descent.chi u W * conj (Descent.chi u W) = (n : ℂ) ^ 2 := by
    rw [hWdef, chi_cross, map_mul, Complex.conj_conj]
    calc _ = (Descent.chi u G * conj (Descent.chi u G)) *
          (Descent.chi u F * conj (Descent.chi u F)) := by ring
      _ = _ := by rw [hGn u (hu0 u hu), hFn u (hu0 u hu)]; ring
  obtain ⟨k, ε, hε, hchiW⟩ := exists_chi_eq_of_channel (p := p) hm hn hdvd hnorm
  have hGrel (u : ZMod m) (hu : (s : ZMod m) * u ≠ 0) :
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
  have hHper : ∀ x, H (x + s) = H x := periodic_of_chi_eq_zero fun u hu => by
    rw [mul_comm] at hu
    have htr := FieldDescent.chi_translate u (-k) F
    simp only [← sub_eq_add_neg, neg_neg] at htr
    rw [hHdef, chi_add, chi_intMul, htr, hGrel u hu]
    push_cast
    ring
  exact ⟨k, ε, hε, H, hHper, fun x => by simp only [hHdef, hGdef]; ring⟩

end Cyclic

section Pinned

open ComplexConjugate

variable {m : ℕ} [NeZero m] {p w : ℕ} [hp : Fact p.Prime]

omit [NeZero m] hp in
/-- `s (j w) ≠ 0` in `ZMod (p s)` for `p ∤ j`, `gcd(p, w) = 1`. -/
theorem natCast_mul_ne_zero_of_coprime_pow {s : ℕ} (hm : m = p * s)
    (hpw : Nat.Coprime p w) (hs0 : 0 < s) {j : ℕ} (hj : ¬ p ∣ j) :
    (s : ZMod m) * ((j : ZMod m) * (w : ZMod m)) ≠ 0 := by
  rw [show (s : ZMod m) * ((j : ZMod m) * (w : ZMod m)) = ((j * w * s : ℕ) : ZMod m) by
      push_cast; ring, Ne, ZMod.natCast_eq_zero_iff, hm]
  intro h
  exact hj ((Nat.Coprime.dvd_mul_right hpw).1 (Nat.dvd_of_mul_dvd_mul_right hs0 h))

/-- **The channel multiplier at order `q = p^(b+1)` for `T ≡ 1 (mod q)`** (`w T = w`,
`gcd(p, w) = 1`): the unit is `1` and the shift lies in the `w`-part,
`F (T x) = F (x − g) + C x`, `w g = 0`, `C` `s`-periodic (`X^(T) = [g] X`). -/
theorem exists_shift_of_channel_pow_of_mul_eq {b s : ℕ} (hm : m = p * s) (hs : s = p ^ b * w)
    (hpw : Nat.Coprime p w) {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0)
    (hnw : Nat.Coprime n w)
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ) (hT : (w : ZMod m) * T = w)
    (hrel : ∀ u : ZMod m, (s : ZMod m) * u ≠ 0 → ∃ η : ℂ, IsIntegral ℤ η ∧
      Descent.chi u (fun x => F (T * x)) * conj (Descent.chi u F) = n * η) :
    ∃ g : ZMod m, (w : ZMod m) * g = 0 ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + s) = C x) ∧
      ∀ x, F (T * x) = F (x - g) + C x := by
  classical
  obtain ⟨k, ε, hε, C, hC, hFT⟩ := exists_shift_of_channel_pow hm hs hn hnw hF T hrel
  have hs0 : 0 < s := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hFn (u : ZMod m) (hu : u ≠ 0) : Descent.chi u F * conj (Descent.chi u F) = n := by
    have := Descent.chi_mul_conj_eq hF hu
    exact_mod_cast this
  have hjw (j : ℕ) (hj : ¬ p ∣ j) :
      (ε : ℂ) * ZMod.stdAddChar ((j : ZMod m) * (w : ZMod m) * k) = 1 := by
    have hu := natCast_mul_ne_zero_of_coprime_pow hm hpw hs0 hj
    have hu0 : (j : ZMod m) * (w : ZMod m) ≠ 0 := fun h => hu (by rw [h, mul_zero])
    have hTinv : (j : ZMod m) * (w : ZMod m) * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) =
        (j : ZMod m) * (w : ZMod m) := by
      calc (j : ZMod m) * (w : ZMod m) * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) =
            (j : ZMod m) * (w * T) * ((T⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [hT]
        _ = (j : ZMod m) * (w : ZMod m) := by rw [mul_assoc, mul_assoc, ← Units.val_mul]; simp
    have h1 : Descent.chi ((j : ZMod m) * (w : ZMod m)) (fun x => F (T * x)) =
        Descent.chi ((j : ZMod m) * (w : ZMod m)) F := by
      rw [KroneckerDescent.chi_comp_mul, hTinv]
    have htr := FieldDescent.chi_translate ((j : ZMod m) * (w : ZMod m)) (-k) F
    simp only [← sub_eq_add_neg, neg_neg] at htr
    have h2 : Descent.chi ((j : ZMod m) * (w : ZMod m)) (fun x => F (T * x)) =
        ε * ZMod.stdAddChar ((j : ZMod m) * (w : ZMod m) * k) *
          Descent.chi ((j : ZMod m) * (w : ZMod m)) F := by
      rw [show (fun x => F (T * x)) = fun x => ε * F (x - k) + C x from funext hFT, chi_add,
        chi_intMul, chi_eq_zero_of_periodic hC (by rwa [mul_comm]), add_zero, htr]
      ring
    have hF0 : Descent.chi ((j : ZMod m) * (w : ZMod m)) F ≠ 0 := by
      intro h0
      have := hFn _ hu0
      rw [h0, zero_mul] at this
      exact hn' this.symm
    have h3 : ((ε : ℂ) * ZMod.stdAddChar ((j : ZMod m) * (w : ZMod m) * k) - 1) *
        Descent.chi ((j : ZMod m) * (w : ZMod m)) F = 0 := by linear_combination h1 - h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hF0)
  have hp1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp.out
  have h1 := hjw 1 hp1
  simp only [Nat.cast_one, one_mul] at h1
  have hεsq : (ε : ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hψinj (a : ZMod m) (ha : (ZMod.stdAddChar a : ℂ) = 1) : a = 0 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m))] at ha
    exact ZMod.injective_stdAddChar ha
  by_cases hp2 : p = 2
  · rcases hε with rfl | rfl
    · have hk : (w : ZMod m) * k = 0 := hψinj _ (by simpa using h1)
      exact ⟨k, hk, C, hC, fun x => by rw [hFT x]; ring⟩
    · subst hp2
      have hωm : (ZMod.stdAddChar ((s : ℕ) : ZMod m) : ℂ) = -1 :=
        (isPrimitiveRoot_stdAddChar_w (p := 2) hm).eq_neg_one_of_two_right
      have hwodd : Odd w := by
        rcases Nat.even_or_odd w with h | h
        · exact absurd (Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.1 h) hpw)
            (by norm_num)
        · exact h
      have hws : (ZMod.stdAddChar ((w : ZMod m) * (s : ZMod m)) : ℂ) = -1 := by
        rw [show (w : ZMod m) * (s : ZMod m) = w • (s : ZMod m) by rw [nsmul_eq_mul],
          AddChar.map_nsmul_eq_pow, hωm, hwodd.neg_one_pow]
      have h2s : (2 : ZMod m) * (s : ZMod m) = 0 := by
        rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) by norm_num, ← Nat.cast_mul, ← hm,
          ZMod.natCast_self]
      have hk : (w : ZMod m) * (k + s) = 0 := by
        apply hψinj
        rw [mul_add, AddChar.map_add_eq_mul, hws]
        push_cast at h1
        linear_combination h1
      refine ⟨k + s, hk, fun x => C x - F (x - k) - F (x - (k + s)), fun x => ?_, fun x => ?_⟩
      · have e1 : x + s - (k + s) = x - k := by ring
        have e2 : x + s - k = x - (k + s) := by linear_combination h2s
        simp only [hC, e1, e2]
        ring
      · rw [hFT x]
        push_cast
        ring
  · have hp2' : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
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
    exact ⟨k, hk, C, hC, fun x => by rw [hFT x]; ring⟩

end Pinned

/-! ### Fibre sums and the Kronecker hypothesis at every character -/

section Fibre

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- The fibre sums of an integer function along `φ`. -/
def fibreSum (φ : G →+ H) (F : G → ℤ) (h : H) : ℤ := ∑ x ∈ fibre φ h, F x

theorem fibreSum_autocorr_eq (φ : G →+ H) (F : G → ℤ) (g' : H) :
    ∑ h, fibreSum φ F h * fibreSum φ F (h + g') = ∑ g ∈ fibre φ g', ∑ x, F x * F (x + g) := by
  simp only [fibreSum, fibre, Finset.sum_mul_sum]
  calc ∑ h, ∑ x ∈ Finset.univ.filter (fun x => φ x = h),
        ∑ y ∈ Finset.univ.filter (fun y => φ y = h + g'), F x * F y
      = ∑ x, ∑ y ∈ Finset.univ.filter (fun y => φ y = φ x + g'), F x * F y := by
        rw [← Finset.sum_fiberwise Finset.univ (fun x => φ x)
          (fun x => ∑ y ∈ Finset.univ.filter (fun y => φ y = φ x + g'), F x * F y)]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.1 hx).2]
    _ = ∑ x, ∑ g ∈ Finset.univ.filter (fun g => φ g = g'), F x * F (x + g) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_nbij' (fun y => y - x) (fun g => x + g) ?_ ?_ ?_ ?_ ?_ <;>
          intro a ha <;> simp_all [map_sub, add_sub_cancel_left]
    _ = ∑ g ∈ Finset.univ.filter (fun g => φ g = g'), ∑ x, F x * F (x + g) :=
        Finset.sum_comm

end Fibre

section Kronecker

open ComplexConjugate

/-- `ψ_m(g y) = ψ_e(y mod e)` for `g e = m`. -/
theorem stdAddChar_natCast_mul_eq {m e g : ℕ} [NeZero m] [NeZero e] (he : g * e = m) (y : ZMod m) :
    (ZMod.stdAddChar ((g : ZMod m) * y) : ℂ) = ZMod.stdAddChar (ZMod.cast y : ZMod e) := by
  have hy : (g : ZMod m) * y = ((g * y.val : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hg : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h => NeZero.ne m (by rw [← he, h, zero_mul])
  have he0 : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h => NeZero.ne m (by rw [← he, h, mul_zero])
  rw [hy, ZMod.cast_eq_val, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast,
    ZMod.toCircle_natCast]
  congr 1
  have hmC : (m : ℂ) = (g : ℂ) * e := by rw [← he]; push_cast; ring
  rw [hmC]
  push_cast
  field_simp

/-- The character value at `g a` of `F` on `ZMod m` is that at `a mod e` of its fibre sums on
`ZMod e`, `g e = m`. -/
theorem chi_fibreSum {m e g : ℕ} [NeZero m] [NeZero e] (he : g * e = m) (φ : ZMod m →+ ZMod e)
    (hφ : ∀ x, φ x = ZMod.cast x) (F : ZMod m → ℤ) (a : ZMod m) :
    Descent.chi ((g : ZMod m) * a) F = Descent.chi (φ a) (fibreSum φ F) := by
  classical
  have hd : e ∣ m := Dvd.intro_left g he
  simp only [Descent.chi, fibreSum, fibre, Int.cast_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (fun x => φ x)
    (fun x => (F x : ℂ) * ZMod.stdAddChar ((g : ZMod m) * a * x))]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
  have hx' : φ x = y := (Finset.mem_filter.1 hx).2
  rw [← hx', mul_assoc, stdAddChar_natCast_mul_eq he, hφ, hφ, ZMod.cast_mul hd]

/-- The Kronecker condition reduces modulo any divisor `e ∣ m`. -/
theorem hq_unitsMap {m e n : ℕ} [NeZero m] (hd : e ∣ m) (T : (ZMod m)ˣ)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ a f : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ f [MOD m / q ^ a]) :
    ∀ q : ℕ, q.Prime → q ∣ n → ∃ a f : ℕ, q ^ a ∣ e ∧
      ((ZMod.unitsMap hd T : (ZMod e)ˣ) : ZMod e).val ≡ q ^ f [MOD e / q ^ a] := by
  intro q hq' hqn
  obtain ⟨a, f, hqa, hT⟩ := hq q hq' hqn
  obtain ⟨i, -, hgi⟩ := (Nat.dvd_prime_pow hq').1 (Nat.gcd_dvd_left (q ^ a) e)
  have hei : q ^ i ∣ e := hgi ▸ Nat.gcd_dvd_right _ _
  refine ⟨i, f, hei, ?_⟩
  have hdiv : e / q ^ i ∣ m / q ^ a := by
    have hl : Nat.lcm (q ^ a) e = q ^ a * (e / q ^ i) := by
      rw [show Nat.lcm (q ^ a) e = q ^ a * e / Nat.gcd (q ^ a) e from rfl, hgi,
        Nat.mul_div_assoc _ hei]
    exact Nat.dvd_div_of_mul_dvd (hl ▸ Nat.lcm_dvd hqa hd)
  have hval : ((ZMod.unitsMap hd T : (ZMod e)ˣ) : ZMod e).val = (T : ZMod m).val % e := by
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply,
      ZMod.cast_eq_val, ZMod.val_natCast]
  rw [hval]
  exact ((Nat.mod_modEq _ e).of_dvd (Nat.div_dvd_of_dvd hei)).trans (hT.of_dvd hdiv)

/-- **The channel hypothesis from Kronecker descent, any `m`.** If `F` on `ZMod m` has
autocorrelation `n [g = 0] + μ` and `T` satisfies the Kronecker condition (each prime `q ∣ n` has
`T ≡ q^f (mod m / q^a)` for some `q^a ∣ m`), then at every `u ≠ 0`,
`χ_u(F(T ·)) · conj χ_u(F) = n η` with `η` an algebraic integer: contract `F` onto `ZMod e`,
`e = m / gcd(u, m)`, where `u` becomes a unit, and apply `exists_chi_mul_eq` there. -/
theorem exists_isIntegral_of_kronecker {m : ℕ} [NeZero m] {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hn : n ≠ 0) (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ a f : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ f [MOD m / q ^ a])
    {u : ZMod m} (hu : u ≠ 0) :
    ∃ η : ℂ, IsIntegral ℤ η ∧
      Descent.chi u (fun x => F (T * x)) * conj (Descent.chi u F) = n * η := by
  classical
  set g := Nat.gcd u.val m with hgdef
  set e := m / g with hedef
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hmpos
  have hge : g * e = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have huval : u.val ≠ 0 := (ZMod.val_ne_zero u).2 hu
  have hglt : g < m := lt_of_le_of_lt
    (Nat.le_of_dvd (Nat.pos_of_ne_zero huval) (Nat.gcd_dvd_left _ _)) (ZMod.val_lt u)
  have he1 : 1 < e := by
    rcases Nat.lt_or_ge 1 e with h | h
    · exact h
    · interval_cases e
      · rw [mul_zero] at hge; omega
      · rw [mul_one] at hge; omega
  have : NeZero e := ⟨by omega⟩
  have : Fact (1 < e) := ⟨he1⟩
  have hd : e ∣ m := Dvd.intro_left g hge
  set φ : ZMod m →+ ZMod e := (ZMod.castHom hd (ZMod e)).toAddMonoidHom with hφdef
  have hφ : ∀ x, φ x = ZMod.cast x := fun x => rfl
  have hφsurj : Function.Surjective φ := ZMod.castHom_surjective hd
  set Fe := fibreSum φ F with hFedef
  have hFe : ∀ h, ∑ y, Fe y * Fe (y + h) = (if h = 0 then (n : ℤ) else 0) + μ * g := by
    intro h
    rw [hFedef, fibreSum_autocorr_eq, Finset.sum_congr rfl fun d _ => hF d, Finset.sum_add_distrib,
      Finset.sum_const, card_fibre_eq hφsurj (c := g) (by rw [ZMod.card, ZMod.card, hge]) h,
      Finset.sum_ite_eq']
    have h0 : (0 : ZMod m) ∈ fibre φ h ↔ h = 0 := by
      simp [fibre, eq_comm]
    by_cases hh : h = 0
    · rw [ite_eq_left (h0.2 hh), ite_eq_left hh, nsmul_eq_mul]; ring
    · rw [ite_eq_right (mt h0.1 hh), ite_eq_right hh, nsmul_eq_mul]; ring
  set a0 := u.val / g with ha0
  have hu_eq : u = (g : ZMod m) * (a0 : ZMod m) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ZMod.natCast_zmod_val]
  have hunit : IsUnit (φ (a0 : ZMod m)) := by
    rw [hφ, ZMod.cast_natCast hd, ZMod.isUnit_iff_coprime]
    exact Nat.coprime_div_gcd_div_gcd hgpos
  set t : (ZMod e)ˣ := ZMod.unitsMap hd T with htdef
  obtain ⟨ε, j, hε, hchi⟩ := KroneckerDescent.exists_chi_mul_eq he1 hn hFe t
    (hq_unitsMap hd T hq)
  set v : (ZMod e)ˣ := hunit.unit * t⁻¹ with hvdef
  have hvt : (v : ZMod e) * t = φ a0 := by
    rw [hvdef, Units.val_mul, mul_assoc, ← Units.val_mul]; simp
  have htinv : ((t⁻¹ : (ZMod e)ˣ) : ZMod e) = φ ((T⁻¹ : (ZMod m)ˣ) : ZMod m) := by
    rw [htdef, ← map_inv, ZMod.unitsMap_def, Units.coe_map, hφ]
    rfl
  have hv : (v : ZMod e) = φ ((a0 : ZMod m) * ((T⁻¹ : (ZMod m)ˣ) : ZMod m)) := by
    rw [hvdef, Units.val_mul, IsUnit.unit_spec, htinv, hφ, hφ, hφ, ZMod.cast_mul hd]
  have hchiu : Descent.chi u F = Descent.chi (φ a0) Fe := by
    rw [hu_eq, chi_fibreSum hge φ hφ]
  have hchiuT : Descent.chi u (fun x => F (T * x)) = Descent.chi (v : ZMod e) Fe := by
    rw [KroneckerDescent.chi_comp_mul, hu_eq, mul_assoc, chi_fibreSum hge φ hφ, ← hv]
  have h := hchi v
  rw [hvt] at h
  have hvn := Descent.chi_mul_conj_eq hFe v.ne_zero
  refine ⟨ε * ZMod.stdAddChar (-((v : ZMod e) * (j : ZMod e))), ?_, ?_⟩
  · rcases hε with rfl | rfl
    · rw [one_mul]; exact isIntegral_stdAddChar _
    · rw [neg_one_mul]; exact (isIntegral_stdAddChar _).neg
  · have hεc : conj ε = ε := by rcases hε with rfl | rfl <;> simp
    rw [hchiuT, hchiu, h, map_mul, map_mul, hεc, ← AddChar.map_neg_eq_conj]
    have : (n : ℂ) = Descent.chi (v : ZMod e) Fe * conj (Descent.chi (v : ZMod e) Fe) := by
      exact_mod_cast hvn.symm
    rw [this]
    ring

end Kronecker

section Combined

open ComplexConjugate

variable {m : ℕ} [NeZero m] {p w : ℕ} [hp : Fact p.Prime]

/-- **Tan 2018 Thm 3.4 at channel order `q = p^(b+1)`, `V = ZMod w`, any `w` prime to `n`.** On
`ZMod m`, `m = p s`, `s = p^b w`, `F` with autocorrelation `n [g = 0] + μ`, `gcd(n, w) = 1`, and a
unit `T` with the Kronecker condition (each prime `q ∣ n` has `T ≡ q^f (mod m / q^a)` for some
`q^a ∣ m`): `F (T x) = ε F (x − k) + C x`, `ε = ±1`, `C` `s`-periodic. -/
theorem exists_shift_of_kronecker_pow {b s : ℕ} (hm : m = p * s) (hs : s = p ^ b * w)
    {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0) (hnw : Nat.Coprime n w)
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ a f : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ f [MOD m / q ^ a]) :
    ∃ (k : ZMod m) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + s) = C x) ∧
      ∀ x, F (T * x) = ε * F (x - k) + C x :=
  exists_shift_of_channel_pow hm hs hn hnw hF T fun _ hu =>
    exists_isIntegral_of_kronecker hn hF T hq fun h => hu (by rw [h, mul_zero])

/-- `exists_shift_of_kronecker_pow` for `T ≡ 1 (mod q)` (`w T = w`), `gcd(p, w) = 1`:
`F (T x) = F (x − g) + C x`, `w g = 0`. -/
theorem exists_shift_of_kronecker_pow_of_mul_eq {b s : ℕ} (hm : m = p * s)
    (hs : s = p ^ b * w) (hpw : Nat.Coprime p w) {F : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0)
    (hnw : Nat.Coprime n w)
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (T : (ZMod m)ˣ) (hT : (w : ZMod m) * T = w)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ a f : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ f [MOD m / q ^ a]) :
    ∃ g : ZMod m, (w : ZMod m) * g = 0 ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + s) = C x) ∧
      ∀ x, F (T * x) = F (x - g) + C x :=
  exists_shift_of_channel_pow_of_mul_eq hm hs hpw hn hnw hF T hT fun _ hu =>
    exists_isIntegral_of_kronecker hn hF T hq fun h => hu (by rw [h, mul_zero])

end Combined

/-! ### Decidable profiles -/

/-- The twisted channel shape as a decidable condition: for some `k` and `ε = ±1`,
`x ↦ F (T x) − ε F (x − k)` is `s`-periodic. -/
def TwistProfile {m : ℕ} (F : ZMod m → ℤ) (T : ZMod m) (s : ℕ) : Prop :=
  ∃ k : ZMod m, ∃ ε ∈ [(1 : ℤ), -1], ∀ x : ZMod m,
    F (T * (x + s)) - F (T * x) = ε * (F (x + s - k) - F (x - k))

instance {m : ℕ} [NeZero m] (F : ZMod m → ℤ) (T : ZMod m) (s : ℕ) :
    Decidable (TwistProfile F T s) := by
  unfold TwistProfile; infer_instance

/-- The untwisted shape: for some `g` with `w g = 0`, `x ↦ F (T x) − F (x − g)` is
`s`-periodic. -/
def ShiftProfilePow {m : ℕ} (F : ZMod m → ℤ) (T : ZMod m) (s w : ℕ) : Prop :=
  ∃ g : ZMod m, (w : ZMod m) * g = 0 ∧ ∀ x : ZMod m,
    F (T * (x + s)) - F (T * x) = F (x + s - g) - F (x - g)

instance {m : ℕ} [NeZero m] (F : ZMod m → ℤ) (T : ZMod m) (s w : ℕ) :
    Decidable (ShiftProfilePow F T s w) := by
  unfold ShiftProfilePow; infer_instance

theorem twistProfile_of_eq {m : ℕ} {F C : ZMod m → ℤ} {T k : ZMod m} {s : ℕ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hC : ∀ x, C (x + s) = C x)
    (h : ∀ x, F (T * x) = ε * F (x - k) + C x) : TwistProfile F T s := by
  refine ⟨k, ε, by rcases hε with rfl | rfl <;> simp, fun x => ?_⟩
  rw [h, h, hC, show x + s - k = x - k + s by ring]
  ring

theorem shiftProfilePow_of_eq {m : ℕ} {F C : ZMod m → ℤ} {T g : ZMod m} {s w : ℕ}
    (hg : (w : ZMod m) * g = 0) (hC : ∀ x, C (x + s) = C x)
    (h : ∀ x, F (T * x) = F (x - g) + C x) : ShiftProfilePow F T s w := by
  refine ⟨g, hg, fun x => ?_⟩
  rw [h, h, hC, show x + s - g = x - g + s by ring]
  ring

end SignedDifferenceSets.ChannelMultiplier

namespace SignedDifferenceSets

open ChannelMultiplier

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- The contraction of an SDS onto `ZMod m` has autocorrelation `(k − λ) [g = 0] + λ c`. -/
theorem IsSDS.contract_autocorr_toNat (hD : IsSDS k lam D) {c m : ℕ} [NeZero m]
    (φ : G →+ ZMod m) (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * m)
    (hn : 0 < (k : ℤ) - lam) (g : ZMod m) :
    ∑ h, contract φ D h * contract φ D (h + g) =
      (if g = 0 then ((((k : ℤ) - lam).toNat : ℕ) : ℤ) else 0) + lam * c := by
  have hcardH : Fintype.card G = c * Fintype.card (ZMod m) := by rw [ZMod.card]; exact hcard
  have hnZ : (((k : ℤ) - lam).toNat : ℤ) = (k : ℤ) - lam := Int.toNat_of_nonneg hn.le
  rw [hnZ]
  by_cases hg : g = 0
  · subst hg
    simp only [add_zero, ite_true]
    rw [hD.contract_sq φ, card_fibre_eq hφ hcardH, Nat.cast_sub (one_le_of_card hcardH),
      Nat.cast_one]
    ring
  · rw [hD.contract_autocorr φ g hg, card_fibre_eq hφ hcardH, ite_eq_right hg, zero_add]

/-- **Tan 2018 Thm 3.4 for an SDS at channel order `q = p^(b+1)`.** Let `φ : G → ZMod m` be onto
(fibres `c`), `m = p s`, `s = p^b w`, `n = k − λ > 0` prime to `w`, and `T` a unit with the
Kronecker condition. Then the contraction `F` has `F (T x) = ε F (x − k') + C x`, `ε = ±1`, `C`
`s`-periodic: its channel `X ∈ ℤ[ζ_q][ZMod w]` has `X^(T) = ± ζ_q^e [g] X`. -/
theorem IsSDS.exists_channel_twist (hD : IsSDS k lam D) {p b w c m s : ℕ} [Fact p.Prime]
    [NeZero m] (hm : m = p * s) (hs : s = p ^ b * w) (φ : G →+ ZMod m)
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * m) (hn : 0 < (k : ℤ) - lam)
    (hnw : Nat.Coprime ((k : ℤ) - lam).toNat w) (T : (ZMod m)ˣ)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ e [MOD m / q ^ a]) :
    ∃ (k' : ZMod m) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + s) = C x) ∧
      ∀ x, contract φ D (T * x) = ε * contract φ D (x - k') + C x := by
  have hnZ : (((k : ℤ) - lam).toNat : ℤ) = (k : ℤ) - lam := Int.toNat_of_nonneg hn.le
  exact exists_shift_of_kronecker_pow hm hs (by omega) hnw
    (hD.contract_autocorr_toNat φ hφ hcard hn) T
    fun q hq' hqn => hq q hq' (by rw [← hnZ]; exact_mod_cast hqn)

/-- The row form of `IsSDS.exists_channel_twist`: the decidable `TwistProfile`. -/
theorem IsSDS.twistProfile (hD : IsSDS k lam D) {p b w c m s : ℕ} [Fact p.Prime]
    [NeZero m] (hm : m = p * s) (hs : s = p ^ b * w) (φ : G →+ ZMod m)
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * m) (hn : 0 < (k : ℤ) - lam)
    (hnw : Nat.Coprime ((k : ℤ) - lam).toNat w) (T : (ZMod m)ˣ)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ e [MOD m / q ^ a]) :
    TwistProfile (contract φ D) T s := by
  obtain ⟨k', ε, hε, C, hC, h⟩ := hD.exists_channel_twist hm hs φ hφ hcard hn hnw T hq
  exact twistProfile_of_eq hε hC h

/-- **`IsSDS.exists_channel_twist` for `T ≡ 1 (mod q)`** (`w T = w`, `gcd(p, w) = 1`): the unit
is `1` and the shift lies in the `w`-part, `X^(T) = [g] X`. -/
theorem IsSDS.exists_channel_shift_pow (hD : IsSDS k lam D) {p b w c m s : ℕ} [Fact p.Prime]
    [NeZero m] (hm : m = p * s) (hs : s = p ^ b * w) (hpw : Nat.Coprime p w) (φ : G →+ ZMod m)
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * m) (hn : 0 < (k : ℤ) - lam)
    (hnw : Nat.Coprime ((k : ℤ) - lam).toNat w) (T : (ZMod m)ˣ) (hT : (w : ZMod m) * T = w)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ e [MOD m / q ^ a]) :
    ∃ g : ZMod m, (w : ZMod m) * g = 0 ∧ ∃ C : ZMod m → ℤ, (∀ x, C (x + s) = C x) ∧
      ∀ x, contract φ D (T * x) = contract φ D (x - g) + C x := by
  have hnZ : (((k : ℤ) - lam).toNat : ℤ) = (k : ℤ) - lam := Int.toNat_of_nonneg hn.le
  exact exists_shift_of_kronecker_pow_of_mul_eq hm hs hpw (by omega) hnw
    (hD.contract_autocorr_toNat φ hφ hcard hn) T hT
    fun q hq' hqn => hq q hq' (by rw [← hnZ]; exact_mod_cast hqn)

/-- The row form of `IsSDS.exists_channel_shift_pow`: the decidable `ShiftProfilePow`. -/
theorem IsSDS.shiftProfilePow (hD : IsSDS k lam D) {p b w c m s : ℕ} [Fact p.Prime]
    [NeZero m] (hm : m = p * s) (hs : s = p ^ b * w) (hpw : Nat.Coprime p w) (φ : G →+ ZMod m)
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * m) (hn : 0 < (k : ℤ) - lam)
    (hnw : Nat.Coprime ((k : ℤ) - lam).toNat w) (T : (ZMod m)ˣ) (hT : (w : ZMod m) * T = w)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ m ∧ (T : ZMod m).val ≡ q ^ e [MOD m / q ^ a]) :
    ShiftProfilePow (contract φ D) T s w := by
  obtain ⟨g, hg, C, hC, h⟩ := hD.exists_channel_shift_pow hm hs hpw φ hφ hcard hn hnw T hT hq
  exact shiftProfilePow_of_eq hg hC h

end SignedDifferenceSets
