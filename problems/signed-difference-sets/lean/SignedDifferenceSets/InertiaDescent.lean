module

public import SignedDifferenceSets.KroneckerDescent
public import SignedDifferenceSets.KleinTomography

/-!
# The inertia descent for `n = p` (F1's Theorem G and inertia descent, H129)

An SDS with `n = k − λ = p` contracts onto `ZMod m`, `m = p e`, `p ≠ e` odd primes, to an integer
`f` with autocorrelation `p [g = 0] + μ`. No such `f` exists (`false_of_inertia`):

* `t ≡ g (mod p)` (`g` a primitive root) and `t ≡ 1 (mod e)` lies in the inertia group of `p`, so
  Kronecker descent (`exists_chi_mul_eq`) gives `χ_(u t)(F) = ε ζ^(u z) χ_u(F)` at every unit `u`,
  for a translate `F` of `f` and some `z` with `e z = 0`.
* Fourier inversion splits `m F` into its unit part `U`, the contraction `cE` to `ZMod e` and the
  contraction `cP` to `ZMod p` (`decomp`).
* If `(ε, z) ≠ (1, 0)`, each `ε ζ^(u z)` is a `(p − 1)`-th root of unity other than `1`, so `U`
  vanishes where `e x = 0` (`unitPart_eq_zero`) and there `e cE = m F − κ`: then `cE ≡ −κ/e` and
  in the end `p ∣ 1` (`false_of_contract_e`).
* If `(ε, z) = (1, 0)`, `U` is `t`-invariant (`unitPart_mul`), so `e ∣ cP(g a) − cP(a)`; descent on
  `ZMod p` makes `p cP − s` `g`-invariant up to sign, and neither sign allows it
  (`false_of_contract_p`).

Theorem G's channel part is Tan 2018 Thm 3.4 (Arasu–Ma 2012 Thm 3.3); the inertia descent for SDS
looks new (R65). `not_hasSDS_of_inertiaRow` closes a row whose `InertiaRow` holds by `decide`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace InertiaDescent

/-! ### Arithmetic in `ZMod (d d')` -/

section Arith

variable {m : ℕ} [NeZero m]

/-- In `ZMod m`, `m = d d'`: `d' w = 0 ↔ d ∣ w.val`. -/
theorem natCast_mul_eq_zero_iff {d d' : ℕ} (hm : m = d * d') (hd' : 0 < d') (w : ZMod m) :
    (d' : ZMod m) * w = 0 ↔ d ∣ w.val := by
  have h : (d' : ZMod m) * w = ((w.val * d' : ℕ) : ZMod m) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]
  rw [h, ZMod.natCast_eq_zero_iff]
  generalize w.val = a
  subst hm
  exact Nat.mul_dvd_mul_iff_right hd'

/-- The kernel of `ZMod m → ZMod d`: `w ↦ 0 ↔ d ∣ w.val`. -/
theorem castHom_eq_zero_iff {d : ℕ} (hdm : d ∣ m) (w : ZMod m) :
    ZMod.castHom hdm (ZMod d) w = 0 ↔ d ∣ w.val := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff]

/-- `d' (y − x) = 0` in `ZMod (d d')` says that `y` and `x` agree in `ZMod d`. -/
theorem natCast_mul_sub_eq_zero_iff {d d' : ℕ} (hm : m = d * d') (hd' : 0 < d') (hdm : d ∣ m)
    (y x : ZMod m) :
    (d' : ZMod m) * (y - x) = 0 ↔ ZMod.castHom hdm (ZMod d) y = ZMod.castHom hdm (ZMod d) x := by
  rw [natCast_mul_eq_zero_iff hm hd', ← castHom_eq_zero_iff hdm, map_sub, sub_eq_zero]

/-- The character sum over the subgroup `d' u = 0` (order `d'`) of `ZMod m`, `m = d d'`. -/
theorem sum_stdAddChar_filter {d d' : ℕ} (hm : m = d * d') (hd : 0 < d) (hd' : 0 < d')
    (w : ZMod m) :
    ∑ u, (if (d' : ZMod m) * u = 0 then (ZMod.stdAddChar (u * w) : ℂ) else 0) =
      if (d : ZMod m) * w = 0 then (d' : ℂ) else 0 := by
  rw [← Finset.sum_filter]
  have hval : ∀ u : ZMod m, (d' : ZMod m) * u = 0 → u = ((d * (u.val / d) : ℕ) : ZMod m) :=
    fun u hu => by
      rw [Nat.mul_div_cancel' ((natCast_mul_eq_zero_iff hm hd' u).1 hu), ZMod.natCast_zmod_val]
  have hbij : ∑ u ∈ univ.filter (fun u : ZMod m => (d' : ZMod m) * u = 0),
      (ZMod.stdAddChar (u * w) : ℂ) =
      ∑ j ∈ range d', (ZMod.stdAddChar ((d : ZMod m) * w) : ℂ) ^ j := by
    refine Finset.sum_nbij' (fun u => u.val / d) (fun j => ((d * j : ℕ) : ZMod m)) ?_ ?_ ?_ ?_ ?_
    · intro u _
      rw [mem_range, Nat.div_lt_iff_lt_mul hd, mul_comm d', ← hm]
      exact ZMod.val_lt u
    · intro j _
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← Nat.cast_mul, show d' * (d * j) = m * j by rw [hm]; ring, Nat.cast_mul,
        ZMod.natCast_self, zero_mul]
    · intro u hu
      exact (hval u (mem_filter.1 hu).2).symm
    · intro j hj
      have hlt : d * j < m := by
        rw [hm]
        exact Nat.mul_lt_mul_of_pos_left (mem_range.1 hj) hd
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left j hd]
    · intro u hu
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
      congr 1
      conv_lhs => rw [hval u (mem_filter.1 hu).2]
      push_cast
      ring
  rw [hbij]
  split_ifs with hw
  · simp [hw]
  · have hne : (ZMod.stdAddChar ((d : ZMod m) * w) : ℂ) ≠ 1 := by
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m)), Ne,
        ZMod.injective_stdAddChar.eq_iff]
      exact hw
    have hpow : (ZMod.stdAddChar ((d : ZMod m) * w) : ℂ) ^ d' = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm d' d,
        ← hm, ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

end Arith

/-! ### Units, and the two subgroups of `ZMod (p e)` -/

section Units

variable {p e m : ℕ} [NeZero m]

theorem mul_eq_zero_or_of_not_isUnit (hm : m = p * e) (hp : p.Prime) (he : e.Prime)
    {u : ZMod m} (hu : ¬ IsUnit u) : (e : ZMod m) * u = 0 ∨ (p : ZMod m) * u = 0 := by
  subst hm
  rw [natCast_mul_eq_zero_iff rfl he.pos, natCast_mul_eq_zero_iff (mul_comm p e) hp.pos]
  rw [← ZMod.natCast_zmod_val u, ZMod.isUnit_iff_coprime] at hu
  by_contra h
  rw [not_or] at h
  have h1 : Nat.Coprime u.val p := ((Nat.Prime.coprime_iff_not_dvd hp).2 h.1).symm
  have h2 : Nat.Coprime u.val e := ((Nat.Prime.coprime_iff_not_dvd he).2 h.2).symm
  exact hu (Nat.Coprime.mul_right h1 h2)

theorem eq_zero_of_mul_eq_zero (hm : m = p * e) (hp : p.Prime) (he : e.Prime) (hpe : p ≠ e)
    {u : ZMod m} (h1 : (e : ZMod m) * u = 0) (h2 : (p : ZMod m) * u = 0) : u = 0 := by
  subst hm
  rw [natCast_mul_eq_zero_iff rfl he.pos] at h1
  rw [natCast_mul_eq_zero_iff (mul_comm p e) hp.pos] at h2
  have hcop : Nat.Coprime p e := (Nat.coprime_primes hp he).2 hpe
  rw [← ZMod.val_eq_zero]
  exact Nat.eq_zero_of_dvd_of_lt (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2) (ZMod.val_lt u)

omit [NeZero m] in
theorem natCast_mul_ne_zero_of_isUnit {d : ℕ} (hd : 0 < d) (hdm : d < m) {u : ZMod m}
    (hu : IsUnit u) : (d : ZMod m) * u ≠ 0 := by
  rw [Ne, hu.mul_left_eq_zero, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hd h) (not_le.2 hdm)

/-- Every `u` is a unit, or `e u = 0`, or `p u = 0`, exactly one way unless `u = 0`. -/
theorem sum_split (hm : m = p * e) (hp : p.Prime) (he : e.Prime) (hpe : p ≠ e) (a : ZMod m → ℂ) :
    ∑ u, a u = ∑ u : (ZMod m)ˣ, a u + ∑ u, (if (e : ZMod m) * u = 0 then a u else 0) +
      ∑ u, (if (p : ZMod m) * u = 0 then a u else 0) - a 0 := by
  classical
  have hp2 := hp.two_le
  have he2 := he.two_le
  have : Fact (1 < m) := ⟨by rw [hm]; nlinarith⟩
  have hem : e < m := by rw [hm]; nlinarith
  have hpm : p < m := by rw [hm]; nlinarith
  have hunits : ∑ u : (ZMod m)ˣ, a u = ∑ u, if IsUnit u then a u else 0 :=
    Fintype.sum_of_injective Units.val Units.val_injective _ _
      (fun u hu => ite_eq_right fun h => hu (Set.mem_range.2 ⟨h.unit, h.unit_spec⟩))
      (fun u => (ite_eq_left u.isUnit).symm)
  have h0 : ∑ u, (if u = 0 then a u else 0) = a 0 := by simp
  rw [hunits, ← h0, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu0 : u = 0
  · subst hu0
    simp
  · by_cases hu : IsUnit u
    · rw [ite_eq_left hu, ite_eq_right (natCast_mul_ne_zero_of_isUnit he.pos hem hu),
        ite_eq_right (natCast_mul_ne_zero_of_isUnit hp.pos hpm hu), ite_eq_right hu0]
      ring
    · rcases mul_eq_zero_or_of_not_isUnit hm hp he hu with h | h
      · have h' : (p : ZMod m) * u ≠ 0 := fun h' => hu0 (eq_zero_of_mul_eq_zero hm hp he hpe h h')
        rw [ite_eq_right hu, ite_eq_left h, ite_eq_right h', ite_eq_right hu0]
        ring
      · have h' : (e : ZMod m) * u ≠ 0 := fun h' => hu0 (eq_zero_of_mul_eq_zero hm hp he hpe h' h)
        rw [ite_eq_right hu, ite_eq_right h', ite_eq_left h, ite_eq_right hu0]
        ring

end Units

/-! ### The unit part and Fourier inversion -/

section Decomp

variable {m : ℕ} [NeZero m]

/-- The unit part `U(x) = ∑_(u unit) χ_u(F) ζ^(−u x)`. -/
noncomputable def unitPart (F : ZMod m → ℤ) (x : ZMod m) : ℂ :=
  ∑ u : (ZMod m)ˣ, Descent.chi (u : ZMod m) F * ZMod.stdAddChar (-((u : ZMod m) * x))

/-- Fourier inversion on `ZMod (p e)`: `m F(x) = U(x) + e cE(x) + p cP(x) − Σ F`, with `cE(x)`
(`cP(x)`) the sum of `F` over the class of `x` in `ZMod e` (`ZMod p`). -/
theorem decomp {p e : ℕ} (hm : m = p * e) (hp : p.Prime) (he : e.Prime) (hpe : p ≠ e)
    (F : ZMod m → ℤ) (x : ZMod m) :
    (m : ℂ) * F x = unitPart F x +
      e * ∑ y, (if (p : ZMod m) * (y - x) = 0 then (F y : ℂ) else 0) +
      p * ∑ y, (if (e : ZMod m) * (y - x) = 0 then (F y : ℂ) else 0) - ∑ y, (F y : ℂ) := by
  have hchi : ∀ u, Descent.chi u F * ZMod.stdAddChar (-(u * x)) =
      ∑ y, (F y : ℂ) * ZMod.stdAddChar (u * (y - x)) := by
    intro u
    rw [Descent.chi, Finset.sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have hsub : ∀ (d d' : ℕ), m = d * d' → 0 < d → 0 < d' →
      ∑ u, (if (d' : ZMod m) * u = 0 then Descent.chi u F * ZMod.stdAddChar (-(u * x)) else 0) =
        d' * ∑ y, (if (d : ZMod m) * (y - x) = 0 then (F y : ℂ) else 0) := by
    intro d d' hdd hd hd'
    calc _ = ∑ u, ∑ y, (F y : ℂ) *
          (if (d' : ZMod m) * u = 0 then (ZMod.stdAddChar (u * (y - x)) : ℂ) else 0) := by
          refine sum_congr rfl fun u _ => ?_
          rw [hchi]
          by_cases h : (d' : ZMod m) * u = 0 <;> simp [h]
      _ = ∑ y, (F y : ℂ) *
          ∑ u, (if (d' : ZMod m) * u = 0 then (ZMod.stdAddChar (u * (y - x)) : ℂ) else 0) := by
          rw [sum_comm]
          simp_rw [mul_sum]
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_stdAddChar_filter hdd hd hd']
          split_ifs <;> ring
  have h0 : Descent.chi 0 F * ZMod.stdAddChar (-(0 * x)) = ∑ y, (F y : ℂ) := by
    simp [Descent.chi]
  rw [← KroneckerDescent.sum_chi_mul_stdAddChar F x,
    sum_split hm hp he hpe (fun u => Descent.chi u F * ZMod.stdAddChar (-(u * x))),
    hsub p e hm hp.pos he.pos, hsub e p (hm.trans (mul_comm p e)) he.pos hp.pos, h0]
  rfl

/-- If `χ_(u t)(F) = ω_u χ_u(F)` at every unit, `ω_u = ε ζ^(u z)` with `t z = z`, `t^N = 1` and
`ω_u ≠ 1`, the unit part vanishes at every `x` with `t x = x`. -/
theorem unitPart_eq_zero {F : ZMod m → ℤ} {T : (ZMod m)ˣ} {ε : ℂ} {z x : ZMod m} {N : ℕ}
    (hrel : ∀ u : (ZMod m)ˣ, Descent.chi ((u : ZMod m) * (T : ZMod m)) F =
      ε * ZMod.stdAddChar ((u : ZMod m) * z) * Descent.chi u F)
    (hTz : (T : ZMod m) * z = z) (hTx : (T : ZMod m) * x = x) (hN : 0 < N) (hTN : T ^ N = 1)
    (hF0 : ∀ u : (ZMod m)ˣ, Descent.chi (u : ZMod m) F ≠ 0)
    (hω : ∀ u : (ZMod m)ˣ, ε * ZMod.stdAddChar ((u : ZMod m) * z) ≠ 1) : unitPart F x = 0 := by
  obtain ⟨ω, hωd⟩ : ∃ ω : (ZMod m)ˣ → ℂ, ∀ u, ω u = ε * ZMod.stdAddChar ((u : ZMod m) * z) :=
    ⟨_, fun _ => rfl⟩
  have hωT : ∀ u i, ω (u * T ^ i) = ω u := by
    intro u i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ T i, ← mul_assoc, hωd (u * T ^ i * T), Units.val_mul, mul_assoc, hTz, ← hωd,
        ih]
  have hiter : ∀ u : (ZMod m)ˣ, ∀ i : ℕ,
      Descent.chi ((u * T ^ i : (ZMod m)ˣ) : ZMod m) F = ω u ^ i * Descent.chi u F := by
    intro u i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ T i, ← mul_assoc, Units.val_mul (u * T ^ i) T, hrel, ← hωd, hωT, ih,
        pow_succ (ω u) i]
      ring
  have hωN : ∀ u, ω u ^ N = 1 := by
    intro u
    have h := hiter u N
    rw [hTN, mul_one] at h
    have h2 : (ω u ^ N - 1) * Descent.chi u F = 0 := by linear_combination -h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (hF0 u))
  have hωT1 : ∀ u, ω (u * T) = ω u := fun u => by simpa using hωT u 1
  have hS : ∀ i : ℕ, unitPart F x = ∑ u : (ZMod m)ˣ,
      ω u ^ i * (Descent.chi (u : ZMod m) F * ZMod.stdAddChar (-((u : ZMod m) * x))) := by
    intro i
    induction i with
    | zero => simp [unitPart]
    | succ i ih =>
      rw [ih]
      refine (Fintype.sum_equiv (Equiv.mulRight T) _ _ fun u => ?_).symm
      simp only [Equiv.coe_mulRight]
      rw [hωT1, Units.val_mul, hrel u, mul_assoc (u : ZMod m), hTx, ← hωd, pow_succ (ω u) i]
      ring
  have hsum : (N : ℂ) * unitPart F x = 0 := by
    calc (N : ℂ) * unitPart F x = ∑ _i ∈ range N, unitPart F x := by simp
      _ = ∑ i ∈ range N, ∑ u : (ZMod m)ˣ,
          ω u ^ i * (Descent.chi (u : ZMod m) F * ZMod.stdAddChar (-((u : ZMod m) * x))) :=
          sum_congr rfl fun i _ => hS i
      _ = ∑ u : (ZMod m)ˣ, (∑ i ∈ range N, ω u ^ i) *
          (Descent.chi (u : ZMod m) F * ZMod.stdAddChar (-((u : ZMod m) * x))) := by
          rw [sum_comm]
          exact sum_congr rfl fun u _ => (sum_mul _ _ _).symm
      _ = 0 := sum_eq_zero fun u _ => by
          have h1 : ω u ≠ 1 := by rw [hωd]; exact hω u
          rw [geom_sum_eq h1, hωN u, sub_self, zero_div, zero_mul]
  exact (mul_eq_zero.1 hsum).resolve_left (Nat.cast_ne_zero.2 hN.ne')

/-- If `χ_(u t)(F) = χ_u(F)` at every unit, the unit part is `t`-invariant. -/
theorem unitPart_mul {F : ZMod m → ℤ} {T : (ZMod m)ˣ}
    (hrel : ∀ u : (ZMod m)ˣ, Descent.chi ((u : ZMod m) * (T : ZMod m)) F = Descent.chi u F)
    (x : ZMod m) :
    unitPart F ((T : ZMod m) * x) = unitPart F x := by
  unfold unitPart
  refine Fintype.sum_equiv (Equiv.mulRight T) _ _ fun u => ?_
  simp only [Equiv.coe_mulRight]
  rw [Units.val_mul, hrel u, mul_assoc]

/-- Fourier inversion: an integer function with no character value is `0`. -/
theorem eq_zero_of_chi {H : ZMod m → ℤ} (h : ∀ u, Descent.chi u H = 0) (x : ZMod m) :
    H x = 0 := by
  have hx := KroneckerDescent.sum_chi_mul_stdAddChar H x
  simp only [h, zero_mul, sum_const_zero] at hx
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  exact_mod_cast (mul_eq_zero.1 hx.symm).resolve_left hm

end Decomp

/-! ### The two contractions -/

/-- The coset sums of an integer function with autocorrelation `n [g = 0] + μ` along a surjection
with fibres of size `c` have autocorrelation `n [d = 0] + μ c`. -/
theorem autocorr_fibreSum {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] {F : G → ℤ} {n μ : ℤ}
    (hF : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then n else 0) + μ) (φ : G →+ H)
    (hφ : Function.Surjective φ) {c : ℕ} (hc : Fintype.card G = c * Fintype.card H) (d : H) :
    ∑ h, (∑ x ∈ fibre φ h, F x) * (∑ x ∈ fibre φ (h + d), F x) =
      (if d = 0 then n else 0) + μ * c := by
  rw [KleinTomography.sum_fibre_autocorr F φ d, sum_congr rfl fun g _ => hF g, sum_add_distrib,
    sum_const, card_fibre_eq hφ hc d, nsmul_eq_mul, Finset.sum_ite_eq']
  have h0 : (0 : G) ∈ fibre φ d ↔ d = 0 := by
    simp [fibre, eq_comm]
  by_cases hd : d = 0
  · rw [ite_eq_left (h0.2 hd), ite_eq_left hd]
    ring
  · rw [ite_eq_right (mt h0.1 hd), ite_eq_right hd]
    ring

/-- `p` prime is not a square. -/
theorem mul_self_ne_prime {p : ℕ} (hp : p.Prime) (r : ℤ) : r * r ≠ p := by
  intro h
  have h2 : r.natAbs * r.natAbs = p := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_mul] using this
  rw [← h2] at hp
  rcases Nat.prime_mul_iff.1 hp with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h4] at h3
    exact Nat.not_prime_one h3
  · rw [h4] at h3
    exact Nat.not_prime_one h3

/-- The contraction to `ZMod e`: if `e c(b) = p e a_b − κ` at every `b` and `c` has
autocorrelation `p [d = 0] + μ p`, then `c ≡ −κ/e (mod p)`, so `p ∣ κ/e`, `p ∣ c`, and
`p ∑ c'² − p ∑ c' c'(· + 1) = 1` (`c = p c'`): impossible. -/
theorem false_of_contract_e {p e : ℕ} [NeZero e] (he : 1 < e) (hp : p.Prime)
    (hpe : ¬ (p : ℤ) ∣ e) {c : ZMod e → ℤ} {μ : ℤ}
    (hc : ∀ d, ∑ b, c b * c (b + d) = (if d = 0 then (p : ℤ) else 0) + μ * p) {κ : ℤ}
    (h : ∀ b, ∃ a : ℤ, (e : ℤ) * c b = (p * e : ℤ) * a - κ) : False := by
  have : Fact (1 < e) := ⟨he⟩
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne e)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨a0, ha0⟩ := h 0
  obtain ⟨κ₁, hκ₁⟩ : (e : ℤ) ∣ κ := ⟨p * a0 - c 0, by linear_combination ha0⟩
  have hcong : ∀ b, (p : ℤ) ∣ c b + κ₁ := by
    intro b
    obtain ⟨a, ha⟩ := h b
    refine ⟨a, mul_left_cancel₀ he0 ?_⟩
    rw [hκ₁] at ha
    linear_combination ha
  have hS1 := hc 1
  rw [ite_eq_right one_ne_zero, zero_add] at hS1
  have hdvd1 : (p : ℤ) ∣ ∑ b, (c b * c (b + 1) - κ₁ * κ₁) := by
    refine dvd_sum fun b _ => ?_
    obtain ⟨x, hx⟩ := hcong b
    obtain ⟨y, hy⟩ := hcong (b + 1)
    exact ⟨x * y * p - x * κ₁ - κ₁ * y, by
      linear_combination (c (b + 1)) * hx + ((p : ℤ) * x - κ₁) * hy⟩
  rw [sum_sub_distrib, hS1, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hdvd1
  have hpek : (p : ℤ) ∣ e * (κ₁ * κ₁) := by
    have h2 := dvd_sub (dvd_mul_left (p : ℤ) μ) hdvd1
    rwa [sub_sub_cancel] at h2
  have hpk : (p : ℤ) ∣ κ₁ := by
    rcases hp'.dvd_or_dvd hpek with h3 | h3
    · exact absurd h3 hpe
    · rcases hp'.dvd_or_dvd h3 with h4 | h4 <;> exact h4
  have hcp : ∀ b, (p : ℤ) ∣ c b := fun b => by
    have h3 := dvd_sub (hcong b) hpk
    rwa [add_sub_cancel_right] at h3
  choose B hB using hcp
  have hS0 := hc 0
  rw [ite_eq_left rfl] at hS0
  simp only [add_zero, hB] at hS0 hS1
  have e0 : ∑ b, (p : ℤ) * B b * (p * B b) = p * p * ∑ b, B b * B b := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  have e1 : ∑ b, (p : ℤ) * B b * (p * B (b + 1)) = p * p * ∑ b, B b * B (b + 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [e0] at hS0
  rw [e1] at hS1
  have h1 : (p : ℤ) * (∑ b, B b * B b - ∑ b, B b * B (b + 1)) = 1 := by
    apply mul_left_cancel₀ hp0
    linear_combination hS0 - hS1
  have h2 : (p : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
  have h3 : p = 1 := by exact_mod_cast h2
  exact hp.one_lt.ne' h3

/-- The contraction to `ZMod p`: `c` with autocorrelation `p [d = 0] + μ`, `g` a primitive root
and `e ∣ c(g a) − c(a)` everywhere, `e ∤ 1`, `e ∤ 2`, is impossible. Descent on `ZMod p` gives
`R(g x) = ±R(x)` for `R = p c(· + b) − s`, `∑ R = 0`, `∑ R² = p² (p − 1)`: with `+` `R(1)² = p`;
with `−` `R = ±p` off `0`, and `e` divides `±1` or `±2`. -/
theorem false_of_contract_p {p e : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (he1 : ¬ (e : ℤ) ∣ 1)
    (he2 : ¬ (e : ℤ) ∣ 2) {c : ZMod p → ℤ} {μ : ℤ}
    (hc : ∀ d, ∑ a, c a * c (a + d) = (if d = 0 then (p : ℤ) else 0) + μ) {g : ZMod p}
    (hg : ∀ a : ZMod p, a ≠ 0 → ∃ i : ℕ, g ^ i = a) (hdiv : ∀ a, (e : ℤ) ∣ c (g * a) - c a) :
    False := by
  classical
  have hp1 : 1 < p := hp.out.one_lt
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)⟩
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  -- `g ≠ 0`, `g ≠ 1`
  obtain ⟨i₀, hi₀⟩ := hg (-1) (neg_ne_zero.2 one_ne_zero)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · rw [h, pow_zero] at hi₀
      exact ZMod.neg_one_ne_one hi₀.symm
    · rw [zero_pow h.ne'] at hi₀
      exact neg_ne_zero.2 one_ne_zero hi₀.symm
  have hg1 : g ≠ 1 := by
    rintro rfl
    rw [one_pow] at hi₀
    exact ZMod.neg_one_ne_one hi₀.symm
  -- descent on `ZMod p`
  set gu : (ZMod p)ˣ := Units.mk0 g hg0
  obtain ⟨ε, j, hε, hchi⟩ := KroneckerDescent.exists_chi_mul_eq (m := p) hp1 hp.out.ne_zero hc gu
    fun q hq hqn => by
      rw [(Nat.prime_dvd_prime_iff_eq hq hp.out).1 hqn]
      refine ⟨1, 0, by simp, ?_⟩
      rw [pow_one, Nat.div_self hp.out.pos]
      exact Nat.modEq_one
  have hchi' : ∀ u : (ZMod p)ˣ, Descent.chi ((u : ZMod p) * g) c =
      ε * ZMod.stdAddChar ((u : ZMod p) * (j : ZMod p)) * Descent.chi u c := hchi
  set b : ZMod p := (j : ZMod p) * (g - 1)⁻¹ with hb
  have hbt : (j : ZMod p) = b * (g - 1) := by
    rw [hb, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hg1), mul_one]
  set f' : ZMod p → ℤ := fun h => c (h + b) with hf'
  have hfix : ∀ u : (ZMod p)ˣ, Descent.chi ((u : ZMod p) * g) f' = ε * Descent.chi u f' := by
    intro u
    have hψ : (ZMod.stdAddChar ((u : ZMod p) * g * -b) : ℂ) *
        ZMod.stdAddChar ((u : ZMod p) * (j : ZMod p)) = ZMod.stdAddChar ((u : ZMod p) * -b) := by
      rw [← AddChar.map_add_eq_mul, hbt]
      congr 1
      ring
    rw [hf', FieldDescent.chi_translate, FieldDescent.chi_translate, hchi' u]
    linear_combination (ε * Descent.chi (u : ZMod p) c) * hψ
  -- sums
  set s := ∑ a, c a with hs
  have hsf : ∑ a, f' a = s := Fintype.sum_equiv (Equiv.addRight b) _ _ fun _ => rfl
  have hsq : ∑ a, f' a * f' a = p + μ := by
    have h0 := hc 0
    rw [ite_eq_left rfl] at h0
    simp only [add_zero] at h0
    rw [← h0]
    exact Fintype.sum_equiv (Equiv.addRight b) _ _ fun _ => rfl
  have hs2 : s ^ 2 = p + μ * p := by
    rw [hs, sum_sq_of_autocorr hc, ZMod.card]
  have hsg : ∑ a, f' (g * a) = s := by
    rw [← hsf]
    exact Fintype.sum_bijective _ (Units.mulLeft_bijective gu) _ _ fun _ => rfl
  -- `R(g x) = σ R(x)`
  have hR : ∀ σ : ℤ, (σ : ℂ) = ε → ∀ x, p * f' (g * x) - s = σ * (p * f' x - s) := by
    intro σ hσ
    have hchiH : ∀ u, Descent.chi u (fun x => p * f' (g * x) - s - σ * (p * f' x - s)) = 0 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp only [Descent.chi, zero_mul, AddChar.map_zero_eq_one, mul_one]
        have h1 : ∑ x, (p * f' (g * x) - s - σ * (p * f' x - s)) = 0 := by
          simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, hsf, hsg,
            nsmul_eq_mul]
          ring
        exact_mod_cast h1
      · set U : (ZMod p)ˣ := Units.mk0 u hu * gu⁻¹ with hU
        have hUg : (U : ZMod p) * g = u := by
          rw [hU, Units.val_mul, Units.val_mk0, mul_assoc]
          rw [show ((gu⁻¹ : (ZMod p)ˣ) : ZMod p) * g = 1 from Units.inv_mul gu, mul_one]
        have hcomp : Descent.chi u (fun x => f' (g * x)) = Descent.chi (U : ZMod p) f' := by
          rw [show (fun x => f' (g * x)) = fun x => f' ((gu : ZMod p) * x) from rfl,
            KroneckerDescent.chi_comp_mul, hU, Units.val_mul, Units.val_mk0]
        have hfU := hfix U
        rw [hUg] at hfU
        have hεε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
        have hcU : Descent.chi (U : ZMod p) f' = ε * Descent.chi u f' := by
          linear_combination (-ε) * hfU - Descent.chi (U : ZMod p) f' * hεε
        have hconst : ∑ x : ZMod p, (ZMod.stdAddChar (u * x) : ℂ) = 0 := by
          simp_rw [mul_comm u]
          rw [Descent.sum_stdAddChar_mul, ite_eq_right hu]
        have e1 : Descent.chi u (fun x => p * f' (g * x) - s - σ * (p * f' x - s)) =
            p * Descent.chi u (fun x => f' (g * x)) - σ * p * Descent.chi u f' -
              ((s : ℂ) - σ * s) * ∑ x : ZMod p, (ZMod.stdAddChar (u * x) : ℂ) := by
          simp only [Descent.chi, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun x _ => ?_
          push_cast
          ring
        rw [e1, hconst, hcomp, hcU, ← hσ]
        ring
    intro x
    have h1 : (p : ℤ) * f' (g * x) - s - σ * (p * f' x - s) = 0 := eq_zero_of_chi hchiH x
    linear_combination h1
  -- the two signs
  have hRpow : ∀ σ : ℤ, (∀ x, p * f' (g * x) - s = σ * (p * f' x - s)) →
      ∀ i : ℕ, ∀ x, p * f' (g ^ i * x) - s = σ ^ i * (p * f' x - s) := by
    intro σ hσ i
    induction i with
    | zero => simp
    | succ i ih =>
      intro x
      rw [pow_succ g i, mul_assoc (g ^ i) g x, ih, hσ, pow_succ σ i]
      ring
  have hRsum : ∑ x, ((p : ℤ) * f' x - s) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, hsf, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hRsq : ∑ x, ((p : ℤ) * f' x - s) * (p * f' x - s) = p * p * p - p * p := by
    have e : ∀ x, ((p : ℤ) * f' x - s) * (p * f' x - s) =
        p * p * (f' x * f' x) - 2 * p * s * f' x + s ^ 2 := fun x => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsq, hsf, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul]
    linear_combination (-(p : ℤ)) * hs2
  have hsplit : ∀ G : ZMod p → ℤ, (∀ x, x ≠ 0 → G x = G 1) → ∑ x, G x = G 0 + (p - 1) * G 1 := by
    intro G hG
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)),
      sum_congr rfl fun x hx => hG x (ne_of_mem_erase hx), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_sub hp1.le, Nat.cast_one]
  have hpow : ∀ x : ZMod p, x ≠ 0 → ∃ i : ℕ, g ^ i * 1 = x := fun x hx => by
    obtain ⟨i, hi⟩ := hg x hx
    exact ⟨i, by rw [mul_one, hi]⟩
  rcases hε with hε | hε
  · -- sign `+1`: `R` is constant off `0`
    have hR1 := hRpow 1 (hR 1 (by simp [hε]))
    have hconst : ∀ x, x ≠ 0 → (p : ℤ) * f' x - s = p * f' 1 - s := fun x hx => by
      obtain ⟨i, rfl⟩ := hpow x hx
      rw [hR1, one_pow, one_mul]
    rw [hsplit _ hconst] at hRsum
    rw [hsplit (fun x => ((p : ℤ) * f' x - s) * (p * f' x - s))
      (fun x hx => by simp only [hconst x hx])] at hRsq
    have h1 : ((p : ℤ) - 1) * p * (((p : ℤ) * f' 1 - s) * (p * f' 1 - s) - p) = 0 := by
      have h0 : (p : ℤ) * f' 0 - s = -((p - 1) * (p * f' 1 - s)) := by linear_combination hRsum
      rw [h0] at hRsq
      linear_combination hRsq
    have hp1Z : ((p : ℤ) - 1) * p ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hp1.ne')) hpZ
    exact mul_self_ne_prime hp.out _ (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hp1Z))
  · -- sign `−1`: `R(0) = 0` and `R = ±p` off `0`
    have hRm := hR (-1) (by simp [hε])
    have hRm' := hRpow (-1) hRm
    have hR0 : (p : ℤ) * f' 0 - s = 0 := by
      have h := hRm 0
      rw [mul_zero] at h
      linarith
    have hsq1 : ∀ x, x ≠ 0 → ((p : ℤ) * f' x - s) * (p * f' x - s) =
        (p * f' 1 - s) * (p * f' 1 - s) := fun x hx => by
      obtain ⟨i, rfl⟩ := hpow x hx
      have h2 : ((-1 : ℤ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
      rw [hRm']
      linear_combination ((p : ℤ) * f' 1 - s) * ((p : ℤ) * f' 1 - s) * h2
    rw [hsplit (fun x => ((p : ℤ) * f' x - s) * (p * f' x - s)) hsq1, hR0] at hRsq
    have hR1sq : ((p : ℤ) * f' 1 - s) * (p * f' 1 - s) = p * p := by
      have h1 : ((p : ℤ) - 1) * (((p : ℤ) * f' 1 - s) * (p * f' 1 - s) - p * p) = 0 := by
        linear_combination hRsq
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left
        (sub_ne_zero.2 (by exact_mod_cast hp1.ne')))
    have hcf : ∀ y, c y = f' (y - b) := fun y => by simp [hf']
    by_cases hb0 : b = 0
    · -- `e ∣ c(g) − c(1) = ∓2`
      have hd := hdiv 1
      rw [hcf, hcf, hb0, sub_zero, sub_zero, mul_one] at hd
      have h1 := hRm 1
      rw [mul_one] at h1
      rcases mul_self_eq_mul_self_iff.1 hR1sq with h2 | h2
      · have h3 : f' g - f' 1 = -2 := by
          apply mul_left_cancel₀ hpZ
          linear_combination h1 - 2 * h2
        rw [h3] at hd
        exact he2 (dvd_neg.1 hd)
      · have h3 : f' g - f' 1 = 2 := by
          apply mul_left_cancel₀ hpZ
          linear_combination h1 - 2 * h2
        rw [h3] at hd
        exact he2 hd
    · -- `e ∣ c(g b) − c(b) = ±1`
      have hd := hdiv b
      rw [hcf, hcf, sub_self] at hd
      have hx0 : g * b - b ≠ 0 := by
        rw [← sub_one_mul]
        exact mul_ne_zero (sub_ne_zero.2 hg1) hb0
      have hsq := hsq1 _ hx0
      rw [hR1sq] at hsq
      have h1 : ((p : ℤ) * (f' (g * b - b) - f' 0)) * (p * (f' (g * b - b) - f' 0)) = p * p := by
        rw [← hsq]
        linear_combination ((p : ℤ) * f' 0 + s - 2 * p * f' (g * b - b)) * hR0
      have h2 : (f' (g * b - b) - f' 0) * (f' (g * b - b) - f' 0) = 1 := by
        apply mul_left_cancel₀ (mul_ne_zero hpZ hpZ)
        linear_combination h1
      rcases mul_self_eq_one_iff.1 h2 with h3 | h3
      · rw [h3] at hd
        exact he1 hd
      · rw [h3] at hd
        exact he1 (dvd_neg.1 hd)

/-! ### The theorem and the rows -/

/-- No integer `f` on `ZMod m`, `m = p e`, `p ≠ e` odd primes, has autocorrelation
`p [g = 0] + μ`, given the inertia element `t` (`t ≡ 1 (mod e)`, `t^(p−1) ≡ 1 (mod m)`, every
unit mod `p` a power of `t`) and `w` with `(t − 1) w ≡ 1 (mod p)`. -/
theorem false_of_inertia {p e m : ℕ} [NeZero m] (hm : m = p * e) (hp : p.Prime) (he : e.Prime)
    (hp2 : p ≠ 2) (he2 : e ≠ 2) (hpe : p ≠ e) {f : ZMod m → ℤ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (p : ℤ) else 0) + μ) {t w : ℕ}
    (hte : t % e = 1) (htm : t ^ (p - 1) % m = 1) (htw : (t - 1) * w % p = 1)
    (hgen : ∀ a : ZMod p, a ≠ 0 → ∃ i : ℕ, (t : ZMod p) ^ i = a) : False := by
  classical
  subst hm
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero e := ⟨he.ne_zero⟩
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have he3 : 3 ≤ e := lt_of_le_of_ne he.two_le (Ne.symm he2)
  have hm1 : 1 < p * e := by nlinarith
  -- the inertia element
  have hT1 : (t : ZMod (p * e)) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, htm, Nat.cast_one]
  set T : (ZMod (p * e))ˣ := Units.ofPowEqOne _ (p - 1) hT1 (by omega)
  have hTv : (T : ZMod (p * e)) = t := rfl
  have hTN : T ^ (p - 1) = 1 := Units.pow_ofPowEqOne hT1 (by omega)
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, Nat.zero_mod] at hte
      exact absurd hte zero_ne_one
    · exact h
  obtain ⟨q, hq⟩ : ∃ q, t = 1 + e * q :=
    ⟨t / e, by have h := Nat.div_add_mod t e; rw [hte] at h; linarith⟩
  have hTe : ∀ y : ZMod (p * e), (e : ZMod (p * e)) * y = 0 → (T : ZMod (p * e)) * y = y := by
    intro y hy
    rw [hTv, hq]
    push_cast
    linear_combination (q : ZMod (p * e)) * hy
  -- descent on the units
  obtain ⟨ε, j, hε, hchi⟩ := KroneckerDescent.exists_chi_mul_eq (m := p * e) hm1 hp.ne_zero hf T
    fun q' hq' hq'p => by
      rw [(Nat.prime_dvd_prime_iff_eq hq' hp).1 hq'p]
      refine ⟨1, 0, by rw [pow_one]; exact dvd_mul_right p e, ?_⟩
      rw [pow_one, pow_zero, Nat.mul_div_cancel_left e hp.pos, hTv, ZMod.val_natCast]
      change t % (p * e) % e = 1 % e
      rw [Nat.mod_mod_of_dvd t (dvd_mul_left e p), hte, Nat.mod_eq_of_lt he.one_lt]
  -- the translate `F = f(· + b)` and `z = j − (t − 1) b` with `e z = 0`
  set b : ZMod (p * e) := (j : ZMod (p * e)) * (w : ZMod (p * e)) with hb
  set z : ZMod (p * e) := (j : ZMod (p * e)) - ((T : ZMod (p * e)) - 1) * b with hz
  have hez : (e : ZMod (p * e)) * z = 0 := by
    obtain ⟨r, hr⟩ : ∃ r, (t - 1) * w = p * r + 1 :=
      ⟨(t - 1) * w / p, by have h := Nat.div_add_mod ((t - 1) * w) p; rw [htw] at h; linarith⟩
    have hT' : ((T : ZMod (p * e)) - 1) * w = p * r + 1 := by
      rw [hTv]
      have h := congrArg (Nat.cast : ℕ → ZMod (p * e)) hr
      push_cast [Nat.cast_sub ht1] at h
      exact h
    have hpe0 : (p : ZMod (p * e)) * e = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
    calc (e : ZMod (p * e)) * z = (e : ZMod (p * e)) * (j - ((T : ZMod (p * e)) - 1) * w * j) := by
          rw [hz, hb]
          ring
      _ = -((j : ZMod (p * e)) * r) * (p * e) := by
          rw [hT']
          ring
      _ = 0 := by rw [hpe0, mul_zero]
  set F : ZMod (p * e) → ℤ := fun h => f (h + b) with hF
  have hrel : ∀ u : (ZMod (p * e))ˣ, Descent.chi ((u : ZMod (p * e)) * (T : ZMod (p * e))) F =
      ε * ZMod.stdAddChar ((u : ZMod (p * e)) * z) * Descent.chi u F := by
    intro u
    have hψ : (ZMod.stdAddChar ((u : ZMod (p * e)) * (T : ZMod (p * e)) * -b) : ℂ) *
        ZMod.stdAddChar ((u : ZMod (p * e)) * (j : ZMod (p * e))) =
        ZMod.stdAddChar ((u : ZMod (p * e)) * z) * ZMod.stdAddChar ((u : ZMod (p * e)) * -b) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hz]
      congr 1
      ring
    rw [hF, FieldDescent.chi_translate, FieldDescent.chi_translate, hchi u]
    linear_combination (ε * Descent.chi (u : ZMod (p * e)) f) * hψ
  have hFac : ∀ g, ∑ h, F h * F (h + g) = (if g = 0 then (p : ℤ) else 0) + μ :=
    fun g => autocorr_translate hf b g
  have hF0 : ∀ u : (ZMod (p * e))ˣ, Descent.chi (u : ZMod (p * e)) F ≠ 0 :=
    KroneckerDescent.chi_ne_zero hm1 hp.ne_zero hFac
  -- the contractions to `ZMod e` and `ZMod p`
  set πE : ZMod (p * e) →+* ZMod e := ZMod.castHom (dvd_mul_left e p) (ZMod e)
  set πP : ZMod (p * e) →+* ZMod p := ZMod.castHom (dvd_mul_right p e) (ZMod p)
  have hπEs : Function.Surjective πE := ZMod.ringHom_surjective _
  have hπPs : Function.Surjective πP := ZMod.ringHom_surjective _
  set cE : ZMod e → ℤ := fun β => ∑ x ∈ fibre πE.toAddMonoidHom β, F x with hcEd
  set cP : ZMod p → ℤ := fun a => ∑ x ∈ fibre πP.toAddMonoidHom a, F x with hcPd
  have hcE : ∀ d, ∑ β, cE β * cE (β + d) = (if d = 0 then (p : ℤ) else 0) + μ * p :=
    autocorr_fibreSum hFac πE.toAddMonoidHom hπEs (by rw [ZMod.card, ZMod.card])
  have hcP : ∀ d, ∑ a, cP a * cP (a + d) = (if d = 0 then (p : ℤ) else 0) + μ * e :=
    autocorr_fibreSum hFac πP.toAddMonoidHom hπPs (by rw [ZMod.card, ZMod.card, mul_comm])
  have hfibE : ∀ x, ∑ y, (if (p : ZMod (p * e)) * (y - x) = 0 then (F y : ℂ) else 0) =
      (cE (πE x) : ℂ) := by
    intro x
    simp only [hcEd, fibre, Int.cast_sum]
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : πE y = πE x
    · rw [ite_eq_left ((natCast_mul_sub_eq_zero_iff (mul_comm p e) hp.pos _ y x).2 h),
        ite_eq_left (show πE.toAddMonoidHom y = πE x from h)]
    · rw [ite_eq_right (mt (natCast_mul_sub_eq_zero_iff (mul_comm p e) hp.pos _ y x).1 h),
        ite_eq_right (show ¬ πE.toAddMonoidHom y = πE x from h)]
  have hfibP : ∀ x, ∑ y, (if (e : ZMod (p * e)) * (y - x) = 0 then (F y : ℂ) else 0) =
      (cP (πP x) : ℂ) := by
    intro x
    simp only [hcPd, fibre, Int.cast_sum]
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : πP y = πP x
    · rw [ite_eq_left ((natCast_mul_sub_eq_zero_iff rfl he.pos _ y x).2 h),
        ite_eq_left (show πP.toAddMonoidHom y = πP x from h)]
    · rw [ite_eq_right (mt (natCast_mul_sub_eq_zero_iff rfl he.pos _ y x).1 h),
        ite_eq_right (show ¬ πP.toAddMonoidHom y = πP x from h)]
  have hdec : ∀ x, ((p * e : ℕ) : ℂ) * F x =
      unitPart F x + e * (cE (πE x) : ℂ) + p * (cP (πP x) : ℂ) - ∑ y, (F y : ℂ) := by
    intro x
    rw [decomp rfl hp he hpe F x, hfibE, hfibP]
  have he1 : ¬ (e : ℤ) ∣ 1 := fun h => by
    have h1 : e ∣ 1 := by exact_mod_cast h
    exact he.one_lt.ne' (Nat.dvd_one.1 h1)
  have he2' : ¬ (e : ℤ) ∣ 2 := fun h => by
    have h1 : e ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd two_pos h1
    omega
  by_cases h10 : ε = 1 ∧ z = 0
  · -- `(ε, z) = (1, 0)`: the unit part is `t`-invariant, so `e ∣ cP(g a) − cP(a)`
    obtain ⟨hε1, hz0⟩ := h10
    have hrel' : ∀ u : (ZMod (p * e))ˣ, Descent.chi ((u : ZMod (p * e)) * (T : ZMod (p * e))) F =
        Descent.chi u F := fun u => by
      rw [hrel u, hε1, hz0, mul_zero, AddChar.map_zero_eq_one, one_mul, one_mul]
    have hte' : (t : ZMod e) = 1 := by rw [← ZMod.natCast_mod, hte, Nat.cast_one]
    have hdivP : ∀ a, (e : ℤ) ∣ cP ((t : ZMod p) * a) - cP a := by
      intro a
      obtain ⟨x, rfl⟩ := hπPs a
      have h1 := hdec x
      have h2 := hdec ((T : ZMod (p * e)) * x)
      rw [unitPart_mul hrel' x] at h2
      have hxE : πE ((T : ZMod (p * e)) * x) = πE x := by
        rw [map_mul, hTv, map_natCast, hte', one_mul]
      have hxP : πP ((T : ZMod (p * e)) * x) = (t : ZMod p) * πP x := by
        rw [map_mul, hTv, map_natCast]
      rw [hxE, hxP] at h2
      refine ⟨F ((T : ZMod (p * e)) * x) - F x, mul_left_cancel₀ (by exact_mod_cast hp.ne_zero :
        (p : ℤ) ≠ 0) ?_⟩
      have h3 : (((p : ℤ) * (cP ((t : ZMod p) * πP x) - cP (πP x)) : ℤ) : ℂ) =
          (((p : ℤ) * (e * (F ((T : ZMod (p * e)) * x) - F x)) : ℤ) : ℂ) := by
        push_cast at h1 h2 ⊢
        linear_combination h1 - h2
      exact_mod_cast h3
    exact false_of_contract_p hp2 he1 he2' hcP hgen hdivP
  · -- `(ε, z) ≠ (1, 0)`: the unit part vanishes where `e x = 0`
    have h2u : IsUnit (2 : ZMod (p * e)) := by
      have h := (ZMod.isUnit_iff_coprime 2 (p * e)).2 (Nat.Coprime.mul_right
        ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
        ((Nat.coprime_primes Nat.prime_two he).2 (Ne.symm he2)))
      simpa using h
    have hω : ∀ u : (ZMod (p * e))ˣ, ε * ZMod.stdAddChar ((u : ZMod (p * e)) * z) ≠ 1 := by
      intro u h
      rcases hε with hε | hε
      · refine h10 ⟨hε, ?_⟩
        rw [hε, one_mul, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p * e)),
          ZMod.injective_stdAddChar.eq_iff] at h
        exact u.isUnit.mul_right_eq_zero.1 h
      · rw [hε] at h
        have hψ : (ZMod.stdAddChar ((u : ZMod (p * e)) * z) : ℂ) = -1 := by
          linear_combination -h
        have h2 : (ZMod.stdAddChar (2 * ((u : ZMod (p * e)) * z)) : ℂ) = 1 := by
          rw [two_mul, AddChar.map_add_eq_mul, hψ]
          norm_num
        rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p * e)),
          ZMod.injective_stdAddChar.eq_iff] at h2
        rw [h2u.mul_right_eq_zero.1 h2, AddChar.map_zero_eq_one] at hψ
        norm_num at hψ
    have hcEκ : ∀ β : ZMod e, ∃ a : ℤ,
        (e : ℤ) * cE β = (p * e : ℤ) * a - (p * cP 0 - ∑ y, F y) := by
      intro β
      obtain ⟨y, hy⟩ := hπEs ((p : ZMod e)⁻¹ * β)
      have hex : (e : ZMod (p * e)) * ((p : ZMod (p * e)) * y) = 0 := by
        rw [← mul_assoc, ← Nat.cast_mul, mul_comm e p, ZMod.natCast_self, zero_mul]
      have hxE : πE ((p : ZMod (p * e)) * y) = β := by
        rw [map_mul, map_natCast, hy, ← mul_assoc,
          ZMod.coe_mul_inv_eq_one p ((Nat.coprime_primes hp he).2 hpe), one_mul]
      have hxP : πP ((p : ZMod (p * e)) * y) = 0 := by
        rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      have hU := unitPart_eq_zero (F := F) (x := (p : ZMod (p * e)) * y) hrel (hTe z hez)
        (hTe _ hex) (by omega : 0 < p - 1) hTN hF0 hω
      have h1 := hdec ((p : ZMod (p * e)) * y)
      rw [hU, hxE, hxP] at h1
      refine ⟨F ((p : ZMod (p * e)) * y), ?_⟩
      have h2 : (((e : ℤ) * cE β : ℤ) : ℂ) = ((((p : ℤ) * e) * F ((p : ZMod (p * e)) * y) -
          (p * cP 0 - ∑ y, F y) : ℤ) : ℂ) := by
        push_cast at h1 ⊢
        linear_combination -h1
      exact_mod_cast h2
    refine false_of_contract_e he.one_lt hp (fun h => hpe ?_) hcE hcEκ
    have h1 : p ∣ e := by exact_mod_cast h
    exact (Nat.prime_dvd_prime_iff_eq hp he).1 h1

/-- A row `Grp ms`, `k`, `λ` contracting onto `ZMod M` (`linMap` by the form `A`, `P` a preimage
of `1`, fibres of size `c`), `M = p e`, `p ≠ e` odd primes, `n = k − λ = p`; `t ≡ 1 (mod e)`,
`t^(p−1) ≡ 1 (mod M)`, `(t − 1) w ≡ 1 (mod p)`, every unit mod `p` a power of `t`. All by trial
division and `List.range`, for `decide +kernel`. -/
def InertiaRow (ms A P : List ℕ) (M c k : ℕ) (lam : ℤ) (p e t w : ℕ) : Prop :=
  MapOk ms [M] [A] ∧ SurjCert ms [M] [A] [P] ∧ ms.prod = c * M ∧ M = p * e ∧ IsPrimeTD p ∧
    IsPrimeTD e ∧ p ≠ 2 ∧ e ≠ 2 ∧ p ≠ e ∧ (k : ℤ) - lam = p ∧ t % e = 1 ∧
    t ^ (p - 1) % M = 1 ∧ (t - 1) * w % p = 1 ∧
    ∀ a ∈ List.range p, a ≠ 0 → ∃ i ∈ List.range p, (t % p) ^ i % p = a

instance (ms A P : List ℕ) (M c k : ℕ) (lam : ℤ) (p e t w : ℕ) :
    Decidable (InertiaRow ms A P M c k lam p e t w) := by
  unfold InertiaRow; infer_instance

/-- A row meeting `InertiaRow` has no SDS: its coset sums on `ZMod M` would be an `f` as in
`false_of_inertia`. -/
theorem not_hasSDS_of_inertiaRow {ms A P : List ℕ} {M c k : ℕ} {lam : ℤ} {p e t w : ℕ}
    (h : InertiaRow ms A P M c k lam p e t w) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hmap, hsurj, hprod, hM, hpT, heT, hp2, he2, hpe, hn, hte, htm, htw, hgen⟩ := h
  have hp := hpT.prime
  have he := heT.prime
  have : NeZero M := ⟨by rw [hM]; exact Nat.mul_ne_zero hp.ne_zero he.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let φ : Grp ms →+ ZMod M := linMap ms [M] [A] hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcard : Fintype.card (Grp ms) = c * Fintype.card (ZMod M) := by
    rw [Grp.card_eq, hprod, ZMod.card]
  have hfib := card_fibre_eq hφ hcard
  have hc1 : 1 ≤ c := one_le_of_card hcard
  have hA : ∀ g, ∑ h, contract φ D h * contract φ D (h + g) =
      (if g = 0 then (p : ℤ) else 0) + lam * c := by
    intro g
    by_cases hg : g = 0
    · subst hg
      rw [ite_eq_left rfl]
      simp only [add_zero]
      rw [hD.contract_sq φ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
      linear_combination hn
    · rw [hD.contract_autocorr φ g hg, hfib, ite_eq_right hg, zero_add]
  refine false_of_inertia hM hp he hp2 he2 hpe hA hte htm htw fun a ha => ?_
  obtain ⟨i, -, hi⟩ := hgen a.val (List.mem_range.2 (ZMod.val_lt a))
    (by rwa [Ne, ZMod.val_eq_zero])
  refine ⟨i, ?_⟩
  rw [← ZMod.natCast_mod t p, ← Nat.cast_pow, ← ZMod.natCast_mod ((t % p) ^ i) p, hi,
    ZMod.natCast_zmod_val]

end InertiaDescent

end SignedDifferenceSets
