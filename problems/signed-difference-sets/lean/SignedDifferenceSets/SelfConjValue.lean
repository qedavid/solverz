module

public import SignedDifferenceSets.CyclicSpectrum

/-!
# The self-conjugate value lemma (transfer C's A1, hand-over H132)

Let `f : ZMod d → ℤ` have autocorrelation `m² [g = 0] + μ`, `m ≠ 0`, and let `-1` lie in the
decomposition group of every prime of `m` modulo `d` (`p^j ≡ −1` modulo the `p`-free part of `d`).
Kronecker descent (`KroneckerDescent.smul_elt_eq`) at complex conjugation gives `X̄ = η X` for
`X = ∑ f(h) ζ^h` and a root of unity `η`, so `η X² = X X̄ = m²`; then `X / m` is integral with a
root of unity as its square, hence `± ζ^i`, and `χ_u(f) = ± m ψ(u i)` at every unit `u`. In
integers: the primitive part is `prim f d = ε m · ram d i` (`exists_prim_eq_ram`), where
`ram d i = prim δ_i d` is the Ramanujan vector `c_d(· − i)` (`chi_ram`). No characters remain:
a search only needs the `2d` vectors `ε m · ram d i`.
-/

@[expose] public section

open NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat

namespace SignedDifferenceSets

namespace SelfConjValue

open CyclicSpectrum

variable {d : ℕ} [NeZero d]

/-- The point mass at `i`. -/
def delta (i : ZMod d) (x : ZMod d) : ℤ := if x = i then 1 else 0

/-- `c_d(· − i)`: the primitive part of the point mass at `i`. -/
def ram (d : ℕ) [NeZero d] (i : ZMod d) : ZMod d → ℤ := prim (delta i) d

theorem chi_delta (u i : ZMod d) : Descent.chi u (delta i) = ZMod.stdAddChar (u * i) := by
  unfold Descent.chi delta
  rw [Finset.sum_eq_single i (fun h _ hh => by simp [hh]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem chi_ram (u i : ZMod d) :
    Descent.chi u (ram d i) =
      if addOrderOf u = d then (d : ℂ) * ZMod.stdAddChar (u * i) else 0 := by
  rw [ram, chi_prim _ d dvd_rfl, chi_delta]

omit [NeZero d] in
theorem coprime_pred (hd : 1 < d) : Nat.gcd (d - 1) d = 1 := by
  have h1 : (d - 1) + 1 = d := by omega
  have : Nat.Coprime (d - 1) ((d - 1) + 1) :=
    Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
  rwa [h1] at this

/-- The self-conjugate value lemma: `prim f d = ε m · ram d i`. -/
theorem exists_prim_eq_ram (hd : 1 < d) {f : ZMod d → ℤ} {m : ℕ} {μ : ℤ} (hm : m ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then ((m * m : ℕ) : ℤ) else 0) + μ)
    (hq : ∀ q : ℕ, q.Prime → q ∣ m * m →
      ∃ a e : ℕ, q ^ a ∣ d ∧ d - 1 ≡ q ^ e [MOD d / q ^ a]) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ i : ZMod d, ∀ z, prim f d z = ε * m * ram d i z := by
  classical
  have : NeZero ((d : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 (NeZero.ne d)⟩
  have : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  set K := CyclotomicField d ℚ
  set t : (ZMod d)ˣ := ZMod.unitOfCoprime (d - 1) (coprime_pred hd) with htdef
  have ht : (t : ZMod d) = -1 := by
    rw [htdef, ZMod.coe_unitOfCoprime, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one,
      zero_sub]
  set σ : Gal(K/ℚ) := (galEquivZMod d K).symm t with hσdef
  have hσ : galEquivZMod d K σ = t := by rw [hσdef, MulEquiv.apply_symm_apply]
  have hmm : m * m ≠ 0 := mul_ne_zero hm hm
  obtain ⟨η, hη, hσX⟩ := KroneckerDescent.smul_elt_eq (K := K) σ hd hmm hf fun q hq' hqn => by
    obtain ⟨a, e, ha, he⟩ := hq q hq' hqn
    refine ⟨a, e, ha, ?_⟩
    rw [hσ, htdef, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact he
  set X := FieldDescent.elt K f with hXdef
  -- `σ X = X̄`
  have hconj : σ • X = FieldDescent.elt K (fun h => f (-h)) := by
    obtain ⟨ρ, hinj⟩ := FieldDescent.exists_ringHom_injective (K := K)
    obtain ⟨b, hb⟩ := FieldDescent.exists_eq_stdAddChar (m := d) ρ hinj
    apply hinj
    have h1 := FieldDescent.ringHom_elt (ρ.comp (MulSemiringAction.toRingHom _ _ σ))
      (FieldDescent.ringHom_comp_smul ρ hb σ) f
    rw [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, hσ, ht] at h1
    rw [h1, FieldDescent.ringHom_elt ρ hb]
    unfold Descent.chi
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun h => by simp [mul_neg]
  have hXX := FieldDescent.mul_elt_neg_eq (K := K) hd hf
  rw [← hconj, hσX] at hXX
  have hηX : η * (X * X) = (m : 𝓞 K) * m := by
    rw [← hXdef] at hXX
    have e : (((m * m : ℕ) : ℤ) : 𝓞 K) = (m : 𝓞 K) * m := by push_cast; ring
    rw [← e, ← hXX]
    ring
  -- `η` is a unit, `X² = m² η^(N−1)`
  set N := if Even d then d else 2 * d with hNdef
  have hN : 0 < N := by rw [hNdef]; split_ifs <;> omega
  have hηinv : η * η ^ (N - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hN]
    exact hη
  have hX2 : X * X = (m : 𝓞 K) * m * η ^ (N - 1) := by
    linear_combination (η ^ (N - 1)) * hηX - (X * X) * hηinv
  -- `ω = X / m` is integral
  set ι := algebraMap (𝓞 K) K
  have hinjι : Function.Injective ι := FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm
  set w : K := ι X / m with hwdef
  have hw2 : w ^ 2 = ι (η ^ (N - 1)) := by
    have h := congrArg ι hX2
    simp only [map_mul, map_natCast] at h
    rw [hwdef, div_pow, div_eq_iff (pow_ne_zero 2 hmK), sq (ι X), h]
    ring
  have hwint : IsIntegral ℤ w :=
    IsIntegral.of_pow two_pos (by rw [hw2]; exact RingOfIntegers.isIntegral_coe _)
  set ω : 𝓞 K := IsIntegralClosure.mk' (𝓞 K) w hwint with hωdef
  have hω : ι ω = w := IsIntegralClosure.algebraMap_mk' _ _ _
  have hXω : X = (m : 𝓞 K) * ω := by
    apply hinjι
    rw [map_mul, map_natCast, hω, hwdef, ← mul_div_assoc, mul_div_cancel_left₀ _ hmK]
  have hω2 : ω ^ 2 = η ^ (N - 1) := by
    apply hinjι
    rw [map_pow, hω, hw2]
  have hω2N : ω ^ (2 * N) = 1 := by
    rw [pow_mul, hω2, ← pow_mul, mul_comm, pow_mul, hη, one_pow]
  have hωu : IsUnit ω := IsUnit.of_pow_eq_one hω2N (by omega)
  have hnorm : ∀ φ : K →+* ℂ, ‖φ ((hωu.unit : 𝓞 K) : K)‖ = 1 := by
    intro φ
    rw [IsUnit.unit_spec]
    have h : ‖φ (ι ω)‖ ^ (2 * N) = 1 := by
      rw [← norm_pow, ← map_pow, ← map_pow, hω2N, map_one, map_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h
  have htor := FieldDescent.pow_torsion_eq_one (m := d) (K := K) hnorm
  have hωN : ω ^ N = 1 := by
    have h1 := congrArg Units.val htor
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h1
    exact h1
  obtain ⟨i, hi⟩ := FieldDescent.eq_pow_or_eq_neg_pow (m := d) (K := K) hωN
  -- the sign
  obtain ⟨ε, hε, hωε⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ω = (ε : 𝓞 K) * (zeta_spec d ℚ K).toInteger ^ i := by
    rcases hi with hi | hi
    · exact ⟨1, Or.inl rfl, by rw [hi]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [hi]; simp⟩
  -- the characters at the units
  have key : ∀ u : (ZMod d)ˣ, Descent.chi (u : ZMod d) f =
      (ε : ℂ) * m * ZMod.stdAddChar ((u : ZMod d) * (i : ZMod d)) := by
    intro u
    obtain ⟨ρ, hρ⟩ := FieldDescent.exists_ringHom (K := K) u
    rw [← FieldDescent.ringHom_elt ρ hρ f, ← hXdef, hXω, hωε, ← FieldDescent.zetaChar_natCast,
      map_mul, map_mul, FieldDescent.ringHom_zetaChar ρ hρ, map_natCast, map_intCast]
    ring
  refine ⟨ε, hε, (i : ZMod d), fun z => ?_⟩
  have hall := eq_of_chi_eq (f := prim f d) (g := fun z => ε * m * ram d (i : ZMod d) z)
    fun u => by
      rw [chi_const_mul, chi_ram, chi_prim f d dvd_rfl]
      split_ifs with hu
      · obtain ⟨uu, rfl⟩ := (addOrderOf_eq_iff_isUnit hd u).1 hu
        rw [key uu]
        push_cast
        ring
      · simp
  exact congrFun hall z

end SelfConjValue

end SignedDifferenceSets
