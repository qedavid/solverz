module

public import SignedDifferenceSets.CyclicSpectrum
public import SignedDifferenceSets.InertiaDescent

/-!
# Confinement (A3 of R78) on `ZMod (p² w)`

Let `f : ZMod m → ℤ`, `m = p² w`, `p` an odd prime, `gcd(p, 2w) = gcd(n, w) = 1`, have
autocorrelation `n [g = 0] + μ`, and let `t ≡ 1 (mod w)` with `t^p = 1`, `1 + t + ⋯ + t^(p−1) = p`
lie in the decomposition group of every prime over `n` on each `ZMod (m / g)`, `g ∣ w`. Then:

* (A1 per level, `exists_level`) Kronecker descent on the coset sums on `ZMod (m / g)`, the orbit
  of `t` and the idempotent `κ ≡ 1 (mod p²)`, `κ ≡ 0 (mod w)` give `χ_(u t)(f) = ζ^(u y_g) χ_u(f)`
  for every `u` with `p ∤ u`, `gcd(u, w) = g`, one `y_g` with `p y_g = 0`.
* (uniformity, `uniform`) `E(x) = ∑_a f(a) f(t a − x)` is an integer function with
  `χ_u(E) = n ζ^(u y_g)` at those `u`; its Fourier sum over them at `y_1` is
  `n ∑_g (ℓ_g if y_g = y_1 else −c_g)` (`sum_level_eq`) and divisible by `p w`; a decided check on
  the subsets of the levels forces `y_g = y_1` for all `g`.
* (A2, A3, `mul_le_of_confined`) a translate `f'` of `f` has `χ_(u t)(f') = χ_u(f')` at every
  `u` with `p ∤ u`, so `f'` is constant on each coset of `P` (order `p`) through an `x` with
  `p ∤ x`; with values in `{0, ±1}`, `∑_x ∑_(z ∈ P) f'(x) (f'(x) − f'(x + z)) = (p − 1) n` and each
  coset adds at most `p² − 1` (`delta_le`): `p (p − 1) n ≤ (m / p) (p² − 1)`.

`not_hasSDS_of_confineRow` closes a row on `ZMod m` whose `ConfineRow` holds by `decide`.
A2 for `n = p^b` is Leung–Schmidt 2005 (Thm B); the signed count, the mixed `n` and the rows: R78.
-/

@[expose] public section

open Finset ComplexConjugate

namespace SignedDifferenceSets

namespace Confinement

variable {m : ℕ} [NeZero m]

/-! ### Characters of the coset sums on `ZMod d` -/

/-- `ζ_m^(g y) = ζ_d^(y mod d)` for `m = g d`. -/
theorem stdAddChar_natCast_mul {g d : ℕ} [NeZero d] (hm : m = g * d) (y : ZMod m) :
    (ZMod.stdAddChar ((g : ZMod m) * y) : ℂ) = ZMod.stdAddChar (ZMod.cast y : ZMod d) := by
  have hg0 : g ≠ 0 := fun h => NeZero.ne m (by rw [hm, h, zero_mul])
  have hg : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hg0
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h1 : (g : ZMod m) * y = (((g * y.val : ℕ) : ℤ) : ZMod m) := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  have h2 : (ZMod.cast y : ZMod d) = (((y.val : ℕ) : ℤ) : ZMod d) := by
    rw [ZMod.cast_eq_val, Int.cast_natCast]
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hmC : (m : ℂ) = g * d := by rw [hm]; push_cast; ring
  congr 1
  rw [hmC]
  push_cast
  field_simp

/-- A character `g x` of `ZMod m` is the character `x mod d` of the coset sums on `ZMod d`. -/
theorem chi_natCast_mul {g d : ℕ} [NeZero d] (hm : m = g * d) (hdm : d ∣ m) (x : ZMod m)
    (f : ZMod m → ℤ) :
    Descent.chi ((g : ZMod m) * x) f =
      Descent.chi (ZMod.cast x : ZMod d)
        (CyclicSpectrum.csum (CyclicSpectrum.castMap hdm) f) := by
  classical
  unfold Descent.chi CyclicSpectrum.csum
  simp only [Int.cast_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (CyclicSpectrum.castMap hdm)
    (fun h => (f h : ℂ) * ZMod.stdAddChar ((g : ZMod m) * x * h))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun h hh => ?_
  have hb : CyclicSpectrum.castMap hdm h = b := (Finset.mem_filter.1 hh).2
  rw [mul_assoc (g : ZMod m), stdAddChar_natCast_mul hm, ← hb, CyclicSpectrum.castMap_apply,
    ZMod.cast_mul hdm]

/-! ### `± ζ^x` of order dividing `p` -/

/-- If `(ε ζ^x)^p = 1`, `ε = ±1`, then `ε ζ^x = ζ^(κ x)` and `(ζ^(κ x))^p = 1`, for `q κ = 0`,
`w (1 − κ) = 0`, `gcd(q, 2w) = gcd(p, 2w) = 1`. -/
theorem eps_mul_eq {p q w : ℕ} (hq : Nat.Coprime q (2 * w)) (hp : Nat.Coprime p (2 * w))
    {κ : ZMod m} (hqκ : (q : ZMod m) * κ = 0) (hwκ : (w : ZMod m) * (1 - κ) = 0) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (x : ZMod m) (h : (ε * ZMod.stdAddChar x) ^ p = 1) :
    ε * ZMod.stdAddChar x = ZMod.stdAddChar (κ * x) ∧
      (ZMod.stdAddChar (κ * x) : ℂ) ^ p = 1 := by
  set A : ℂ := ZMod.stdAddChar (κ * x) with hA
  set B : ℂ := ε * ZMod.stdAddChar ((1 - κ) * x) with hB
  have hsplit : (ZMod.stdAddChar x : ℂ) =
      ZMod.stdAddChar (κ * x) * ZMod.stdAddChar ((1 - κ) * x) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hAB : ε * (ZMod.stdAddChar x : ℂ) = A * B := by
    rw [hsplit, hA, hB]
    ring
  have hAq : A ^ q = 1 := by
    rw [hA, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc, hqκ, zero_mul,
      AddChar.map_zero_eq_one]
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hBw : B ^ (2 * w) = 1 := by
    have h0 : ((2 * w : ℕ) : ZMod m) * ((1 - κ) * x) = 0 := by
      push_cast
      linear_combination (2 * x) * hwκ
    rw [hB, mul_pow, pow_mul, hε2, one_pow, one_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      h0, AddChar.map_zero_eq_one]
  have hABp : A ^ p * B ^ p = 1 := by rw [← mul_pow, ← hAB, h]
  have hX2w : (A ^ p) ^ (2 * w) = 1 := by
    have h1 : (A ^ p * B ^ p) ^ (2 * w) = 1 := by rw [hABp, one_pow]
    have h2 : (B ^ p) ^ (2 * w) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hBw, one_pow]
    rwa [mul_pow, h2, mul_one] at h1
  have hXq : (A ^ p) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hAq, one_pow]
  have hX : A ^ p = 1 := by
    have := (pow_gcd_eq_one (a := A ^ p) (m := q) (n := 2 * w)).2 ⟨hXq, hX2w⟩
    rwa [Nat.Coprime.gcd_eq_one hq, pow_one] at this
  have hBp : B ^ p = 1 := by rwa [hX, one_mul] at hABp
  have hB1 : B = 1 := by
    have := (pow_gcd_eq_one (a := B) (m := p) (n := 2 * w)).2 ⟨hBp, hBw⟩
    rwa [Nat.Coprime.gcd_eq_one hp, pow_one] at this
  exact ⟨by rw [hAB, hB1, mul_one], hX⟩

/-! ### A1 at one level -/

/-- Kronecker descent at the level `g ∣ w` (`m = p^a w`): one sign `ε` and one `j` with
`χ_(u t)(f) = ε ζ^(u j) χ_u(f)` at every `u` with `p ∤ u`, `gcd(u, w) = g`, and the orbit of `t`
(`t^r = 1`) gives `ε^r ζ^(u j (1 + t + ⋯ + t^(r−1))) = 1` there. -/
theorem level_rel {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    {p a w : ℕ} (hp : p.Prime) (ha : 0 < a) (hm : m = p ^ a * w) (t : (ZMod m)ˣ) {r : ℕ}
    (htr : (t : ZMod m) ^ r = 1) {g : ℕ} (hg : g ∣ w)
    (hinert : ∀ r : ℕ, r.Prime → r ∣ n → ∃ a e : ℕ, r ^ a ∣ m / g ∧
      (t : ZMod m).val % (m / g) ≡ r ^ e [MOD m / g / r ^ a]) :
    ∃ (ε : ℂ) (j : ℕ), (ε = 1 ∨ ε = -1) ∧ ∀ u : ZMod m, ¬ p ∣ u.val → Nat.gcd u.val w = g →
      Descent.chi (u * (t : ZMod m)) f =
          ε * ZMod.stdAddChar (u * (j : ZMod m)) * Descent.chi u f ∧
        ε ^ r * ZMod.stdAddChar (u * ((j : ZMod m) * ∑ l ∈ range r, (t : ZMod m) ^ l)) = 1 := by
  classical
  have hw0 : w ≠ 0 := fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hg0 : g ≠ 0 := fun h => hw0 (Nat.eq_zero_of_zero_dvd (h ▸ hg))
  have hwm : w ∣ m := Dvd.intro_left (p ^ a) hm.symm
  have hgm : g ∣ m := hg.trans hwm
  set d := m / g with hd
  have hgd : m = g * d := (Nat.mul_div_cancel' hgm).symm
  have hd' : d = p ^ a * (w / g) := by rw [hd, hm, Nat.mul_div_assoc _ hg]
  have hdm : d ∣ m := Dvd.intro_left g hgd.symm
  have hwg : 0 < w / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hg)
    (Nat.pos_of_ne_zero hg0)
  have hpa : 1 < p ^ a := Nat.one_lt_pow ha.ne' hp.one_lt
  have hd1 : 1 < d := by
    rw [hd']
    nlinarith
  have : NeZero d := ⟨by omega⟩
  set G := CyclicSpectrum.csum (CyclicSpectrum.castMap hdm) f with hGdef
  have hcard : Fintype.card (ZMod m) = g * Fintype.card (ZMod d) := by
    rw [ZMod.card, ZMod.card, hgd]
  have hG : ∀ x, ∑ h, G h * G (h + x) = (if x = 0 then (n : ℤ) else 0) + μ * g :=
    fun x => InertiaDescent.autocorr_fibreSum hf (CyclicSpectrum.castMap hdm)
      (CyclicSpectrum.castMap_surjective hdm) hcard x
  set ψ := ZMod.castHom hdm (ZMod d) with hψ
  set td : (ZMod d)ˣ := ZMod.unitsMap hdm t with htd
  have htdv : (td : ZMod d) = ψ (t : ZMod m) := by
    rw [htd, ZMod.unitsMap_val, hψ, ZMod.castHom_apply]
  have hcast : ∀ y : ZMod m, (ZMod.cast y : ZMod d) = ψ y := fun y => by
    rw [hψ, ZMod.castHom_apply]
  obtain ⟨ε, j, hε, hchi⟩ := KroneckerDescent.exists_chi_mul_eq hd1 hn hG td
    fun r hr hrn => by
      obtain ⟨a, e, ha, he⟩ := hinert r hr hrn
      refine ⟨a, e, ha, ?_⟩
      rw [htdv, ← hcast, ZMod.cast_eq_val, ZMod.val_natCast]
      exact he
  -- the relation and the orbit at one `u` of the level
  refine ⟨ε, j, hε, fun u hpu hgu => ?_⟩
  set x0 := u.val / g with hx0
  have hux : u.val = g * x0 :=
    (Nat.mul_div_cancel' (hgu ▸ Nat.gcd_dvd_left u.val w)).symm
  have hu : u = (g : ZMod m) * (x0 : ZMod m) := by
    rw [← Nat.cast_mul, ← hux, ZMod.natCast_zmod_val]
  have hcop1 : Nat.Coprime x0 (w / g) := by
    have := Nat.coprime_div_gcd_div_gcd (m := u.val) (n := w)
      (by rw [hgu]; exact Nat.pos_of_ne_zero hg0)
    rwa [hgu] at this
  have hpx : ¬ p ∣ x0 := fun h => hpu (hux ▸ Dvd.dvd.mul_left h g)
  have hxp : Nat.Coprime x0 p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpx).symm
  have hcop : Nat.Coprime x0 d := by
    rw [hd']
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right a hxp) hcop1
  set xu : (ZMod d)ˣ := ZMod.unitOfCoprime x0 hcop with hxudef
  have hxu : (xu : ZMod d) = ψ (x0 : ZMod m) := by
    rw [hxudef, ZMod.coe_unitOfCoprime, map_natCast]
  have hchiu : Descent.chi u f = Descent.chi (xu : ZMod d) G := by
    rw [hxu, hu, chi_natCast_mul hgd hdm, hcast]
  have hchiut : Descent.chi (u * (t : ZMod m)) f =
      Descent.chi ((xu : ZMod d) * (td : ZMod d)) G := by
    rw [hu, mul_assoc, chi_natCast_mul hgd hdm, hcast, map_mul, hxu, htdv]
  have hζ : ∀ y : ZMod m, (ZMod.stdAddChar ((xu : ZMod d) * ψ y) : ℂ) =
      ZMod.stdAddChar (u * y) := by
    intro y
    rw [hxu, ← map_mul, ← hcast, ← stdAddChar_natCast_mul hgd, ← mul_assoc, ← hu]
  have hj : ((j : ℕ) : ZMod d) = ψ (j : ZMod m) := (map_natCast ψ j).symm
  have h0 := KroneckerDescent.chi_ne_zero hd1 hn hG xu
  refine ⟨?_, ?_⟩
  · rw [hchiut, hchi xu, hj, hζ, hchiu]
  · have hpow := KroneckerDescent.chi_mul_pow_eq hchi xu r
    have htd1 : (td : ZMod d) ^ r = 1 := by rw [htdv, ← map_pow, htr, map_one]
    have hsum : ∑ l ∈ range r, (td : ZMod d) ^ l = ψ (∑ l ∈ range r, (t : ZMod m) ^ l) := by
      rw [htdv]
      simp only [← map_pow]
      rw [← map_sum]
    rw [htd1, mul_one, hsum, hj, mul_assoc (xu : ZMod d), ← map_mul, hζ] at hpow
    have h2 : (ε ^ r * ZMod.stdAddChar
        (u * ((j : ZMod m) * ∑ l ∈ range r, (t : ZMod m) ^ l)) - 1) *
        Descent.chi (xu : ZMod d) G = 0 := by linear_combination -hpow
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h0)

/-- A1 at the level `g ∣ w`: Kronecker descent on the coset sums on `ZMod (m / g)`, the orbit of
`t` and `κ` give one `y` with `p y = 0` and `χ_(u t)(f) = ζ^(u y) χ_u(f)` at every `u` with
`p ∤ u` and `gcd(u, w) = g`. -/
theorem exists_level {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    {p w : ℕ} (hp : p.Prime) (hm : m = p * p * w) (hq : Nat.Coprime (p * p) (2 * w))
    (hpw : Nat.Coprime p (2 * w)) (t : (ZMod m)ˣ) (htp : (t : ZMod m) ^ p = 1)
    (hS : ∑ l ∈ range p, (t : ZMod m) ^ l = p) {κ : ZMod m}
    (hqκ : ((p * p : ℕ) : ZMod m) * κ = 0) (hwκ : (w : ZMod m) * (1 - κ) = 0)
    {g : ℕ} (hg : g ∣ w) (hs : ∃ s : ZMod m, s * g * κ = κ)
    (hinert : ∀ r : ℕ, r.Prime → r ∣ n → ∃ a e : ℕ, r ^ a ∣ m / g ∧
      (t : ZMod m).val % (m / g) ≡ r ^ e [MOD m / g / r ^ a]) :
    ∃ y : ZMod m, (p : ZMod m) * y = 0 ∧ ∀ u : ZMod m, ¬ p ∣ u.val → Nat.gcd u.val w = g →
      Descent.chi (u * (t : ZMod m)) f = ZMod.stdAddChar (u * y) * Descent.chi u f := by
  classical
  have hw0 : w ≠ 0 := fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hp2 := hp.two_le
  obtain ⟨ε, j, hε, hrel0⟩ := level_rel hn hf hp two_pos (by rw [hm, sq]) t htp hg hinert
  have hu_rel : ∀ u : ZMod m, ¬ p ∣ u.val → Nat.gcd u.val w = g →
      Descent.chi (u * (t : ZMod m)) f =
          ε * ZMod.stdAddChar (u * (j : ZMod m)) * Descent.chi u f ∧
        (ε * ZMod.stdAddChar (u * (j : ZMod m))) ^ p = 1 := by
    intro u hpu hgu
    obtain ⟨h1, h2⟩ := hrel0 u hpu hgu
    refine ⟨h1, ?_⟩
    rw [hS] at h2
    rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      show (p : ZMod m) * (u * (j : ZMod m)) = u * ((j : ZMod m) * (p : ZMod m)) by ring]
    exact h2
  obtain ⟨s, hs⟩ := hs
  have hglt : g < m := by
    have hgw : g ≤ w := Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hg
    have h4 : 4 * w ≤ p * p * w := Nat.mul_le_mul_right w (by nlinarith)
    omega
  have hgv : ((g : ZMod m)).val = g := ZMod.val_natCast_of_lt hglt
  have hpg : ¬ p ∣ g := fun h => by
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_right hg 2) hpw
    exact hp.one_lt.ne' (this.eq_one_of_dvd h)
  refine ⟨κ * (j : ZMod m), ?_, fun u hpu hgu => ?_⟩
  · obtain ⟨-, hpow⟩ := hu_rel g (by rwa [hgv]) (by rw [hgv]; exact Nat.gcd_eq_left hg)
    obtain ⟨-, hA⟩ := eps_mul_eq hq hpw hqκ hwκ hε _ hpow
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m)),
      ZMod.injective_stdAddChar.eq_iff, nsmul_eq_mul] at hA
    calc (p : ZMod m) * (κ * j) = s * ((p : ZMod m) * (κ * ((g : ZMod m) * j))) := by
          linear_combination (-(p : ZMod m) * j) * hs
      _ = 0 := by rw [hA, mul_zero]
  · obtain ⟨hrel, hpow⟩ := hu_rel u hpu hgu
    obtain ⟨heq, -⟩ := eps_mul_eq hq hpw hqκ hwκ hε _ hpow
    rw [hrel, heq]
    congr 2
    ring

/-! ### Uniformity across the levels -/

/-- Over `u` with `p ∤ u` and `gcd(u, w) = g`, `∑ ζ^(u z) = −c_g` for `z ≠ 0` with `p z = 0`, where
`c_g = #{u : p ∣ u, gcd(u, w) = g}` (shifting by `w` kills the sum over all `u` of the level). -/
theorem sum_level_eq {p w : ℕ} (hm : m = p * p * w) (hpw : Nat.Coprime p w) (hp1 : 1 < p)
    (g : ℕ) {z : ZMod m} (hz : (p : ZMod m) * z = 0) (hz0 : z ≠ 0) :
    ∑ u : ZMod m, (if ¬ p ∣ u.val ∧ Nat.gcd u.val w = g then
      (ZMod.stdAddChar (u * z) : ℂ) else 0) =
      -((univ.filter fun u : ZMod m => p ∣ u.val ∧ Nat.gcd u.val w = g).card : ℂ) := by
  classical
  have hw0 : w ≠ 0 := fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hwm : w ∣ m := Dvd.intro_left (p * p) hm.symm
  have hwlt : w < m := by
    have h4 : 4 * w ≤ p * p * w := Nat.mul_le_mul_right w (by nlinarith)
    omega
  have hshift : ∀ u : ZMod m, Nat.gcd (u + (w : ZMod m)).val w = Nat.gcd u.val w := by
    intro u
    rw [ZMod.val_add, ZMod.val_natCast_of_lt hwlt, Nat.gcd_comm, Nat.gcd_rec,
      Nat.mod_mod_of_dvd _ hwm, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]
  have hwz : (w : ZMod m) * z ≠ 0 := by
    intro h
    obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.2 hpw
    apply hz0
    have h1 : ((α * p + β * w : ℤ) : ZMod m) = 1 := by rw [hαβ, Int.cast_one]
    push_cast at h1
    calc z = ((α : ZMod m) * p + β * w) * z := by rw [h1, one_mul]
      _ = 0 := by linear_combination (α : ZMod m) * hz + (β : ZMod m) * h
  set F : ZMod m → ℂ := fun u =>
    if Nat.gcd u.val w = g then (ZMod.stdAddChar (u * z) : ℂ) else 0 with hF
  have hfull : ∑ u, F u = 0 := by
    have hs : ∑ u, ZMod.stdAddChar ((w : ZMod m) * z) * F u = ∑ u, F u := by
      refine Fintype.sum_equiv (Equiv.addRight (w : ZMod m)) _ _ fun u => ?_
      simp only [hF, Equiv.coe_addRight, hshift]
      split_ifs
      · rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      · rw [mul_zero]
    have hne : (ZMod.stdAddChar ((w : ZMod m) * z) : ℂ) ≠ 1 := by
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := m)), Ne,
        ZMod.injective_stdAddChar.eq_iff]
      exact hwz
    rw [← Finset.mul_sum] at hs
    have h2 : ((ZMod.stdAddChar ((w : ZMod m) * z) : ℂ) - 1) * ∑ u, F u = 0 := by
      linear_combination hs
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)
  have hsplit : ∀ u : ZMod m, F u =
      (if ¬ p ∣ u.val ∧ Nat.gcd u.val w = g then (ZMod.stdAddChar (u * z) : ℂ) else 0) +
        (if p ∣ u.val ∧ Nat.gcd u.val w = g then 1 else 0) := by
    intro u
    by_cases hg : Nat.gcd u.val w = g
    · by_cases hpu : p ∣ u.val
      · have huz : u * z = 0 := by
          obtain ⟨a, ha⟩ := hpu
          rw [← ZMod.natCast_zmod_val u, ha, Nat.cast_mul]
          linear_combination (a : ZMod m) * hz
        simp only [hF]
        rw [ite_eq_left hg, ite_eq_right (fun h => h.1 hpu), ite_eq_left ⟨hpu, hg⟩, huz,
          AddChar.map_zero_eq_one, zero_add]
      · simp only [hF]
        rw [ite_eq_left hg, ite_eq_left ⟨hpu, hg⟩, ite_eq_right (fun h => hpu h.1), add_zero]
    · simp only [hF]
      rw [ite_eq_right hg, ite_eq_right (fun h => hg h.2), ite_eq_right (fun h => hg h.2),
        add_zero]
  rw [Finset.sum_congr rfl fun u _ => hsplit u, Finset.sum_add_distrib, Finset.sum_boole]
    at hfull
  linear_combination hfull

/-- The character sum over the subgroup `d' u = 0`: `d'` times the sum of `F` over `d (y − x) = 0`
(`m = d d'`). -/
theorem sum_filter_chi {d d' : ℕ} (hm : m = d * d') (hd : 0 < d) (hd' : 0 < d')
    (F : ZMod m → ℤ) (x : ZMod m) :
    ∑ u, (if (d' : ZMod m) * u = 0 then Descent.chi u F * ZMod.stdAddChar (-(u * x)) else 0) =
      d' * ∑ y, (if (d : ZMod m) * (y - x) = 0 then (F y : ℂ) else 0) := by
  have hchi : ∀ u, Descent.chi u F * ZMod.stdAddChar (-(u * x)) =
      ∑ y, (F y : ℂ) * ZMod.stdAddChar (u * (y - x)) := by
    intro u
    rw [Descent.chi, Finset.sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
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
        rw [InertiaDescent.sum_stdAddChar_filter hm hd hd']
        split_ifs <;> ring

/-- Uniformity: if every level `g ∣ w` has `χ_(u t)(f) = ζ^(u Y_g) χ_u(f)` (`p Y_g = 0`) and the
subset check holds for the level counts `ℓ_g`, `c_g`, then `Y_g = Y_1` for every `g`. -/
theorem uniform {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    {p w : ℕ} (hp : p.Prime) (hm : m = p * p * w) (hpw : Nat.Coprime p w) (t : ZMod m)
    (Y : ℕ → ZMod m)
    (hY : ∀ g ∈ w.divisors, (p : ZMod m) * Y g = 0 ∧ ∀ u : ZMod m, ¬ p ∣ u.val →
      Nat.gcd u.val w = g → Descent.chi (u * t) f = ZMod.stdAddChar (u * Y g) * Descent.chi u f)
    (ℓ c : ℕ → ℕ)
    (hℓ : ∀ g ∈ w.divisors,
      ℓ g = (univ.filter fun u : ZMod m => ¬ p ∣ u.val ∧ Nat.gcd u.val w = g).card)
    (hc : ∀ g ∈ w.divisors,
      c g = (univ.filter fun u : ZMod m => p ∣ u.val ∧ Nat.gcd u.val w = g).card)
    (hsub : ∀ S ∈ w.divisors.powerset, 1 ∈ S →
      ((p * w : ℕ) : ℤ) ∣ n * ∑ g ∈ w.divisors, (if g ∈ S then (ℓ g : ℤ) else -(c g : ℤ)) →
        S = w.divisors) :
    ∀ g ∈ w.divisors, Y g = Y 1 := by
  classical
  have hw0 : w ≠ 0 := fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hp1 := hp.one_lt
  have hpw' : 0 < p * w := Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hw0)
  have hm' : m = p * (p * w) := by rw [hm, mul_assoc]
  have h1d : 1 ∈ w.divisors := Nat.one_mem_divisors.2 hw0
  set y0 := Y 1 with hy0
  set E : ZMod m → ℤ := fun x => ∑ a, f a * f (t * a - x) with hEdef
  have hconj : ∀ u, conj (Descent.chi u f) = ∑ b, (f b : ℂ) * ZMod.stdAddChar (-(u * b)) := by
    intro u
    simp only [Descent.chi, map_sum, map_mul, map_intCast, AddChar.map_neg_eq_conj]
  have hE : ∀ u, Descent.chi u E = Descent.chi (u * t) f * conj (Descent.chi u f) := by
    intro u
    rw [hconj, show Descent.chi (u * t) f = ∑ a, (f a : ℂ) * ZMod.stdAddChar (u * t * a) from rfl,
      Finset.sum_mul_sum]
    unfold Descent.chi
    simp only [hEdef, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv (Equiv.subLeft (t * a)) _ _ fun x => ?_
    simp only [Equiv.subLeft_apply]
    have hψ : (ZMod.stdAddChar (u * t * a) : ℂ) * ZMod.stdAddChar (-(u * (t * a - x))) =
        ZMod.stdAddChar (u * x) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (-(f a : ℂ) * f (t * a - x)) * hψ
  have hfaith : ∀ u : ZMod m, ¬ p ∣ u.val →
      Descent.chi u E = (n : ℂ) * ZMod.stdAddChar (u * Y (Nat.gcd u.val w)) := by
    intro u hpu
    have hg : Nat.gcd u.val w ∈ w.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
    have hu0 : u ≠ 0 := fun h => hpu (by rw [h, ZMod.val_zero]; exact dvd_zero p)
    rw [hE, (hY _ hg).2 u hpu rfl, mul_assoc, Descent.chi_mul_conj_eq hf hu0]
    push_cast
    ring
  have hF := KroneckerDescent.sum_chi_mul_stdAddChar E y0
  have hsplit : ∑ u, Descent.chi u E * ZMod.stdAddChar (-(u * y0)) =
      ∑ u, (if ((p * w : ℕ) : ZMod m) * u = 0 then
        Descent.chi u E * ZMod.stdAddChar (-(u * y0)) else 0) +
      ∑ u, (if ¬ p ∣ u.val then Descent.chi u E * ZMod.stdAddChar (-(u * y0)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := InertiaDescent.natCast_mul_eq_zero_iff hm' hpw' u
    by_cases hpu : p ∣ u.val
    · rw [ite_eq_left (this.2 hpu), ite_eq_right (not_not.2 hpu), add_zero]
    · rw [ite_eq_right (mt this.1 hpu), ite_eq_left hpu, zero_add]
  have hpart2 : ∑ u, (if ¬ p ∣ u.val then
      Descent.chi u E * ZMod.stdAddChar (-(u * y0)) else 0) =
      (n : ℂ) * ∑ g ∈ w.divisors, (if Y g = y0 then (ℓ g : ℂ) else -(c g : ℂ)) := by
    have h1 : ∀ u : ZMod m, (if ¬ p ∣ u.val then
        Descent.chi u E * ZMod.stdAddChar (-(u * y0)) else 0) =
        (n : ℂ) * ∑ g ∈ w.divisors, (if ¬ p ∣ u.val ∧ Nat.gcd u.val w = g then
          (ZMod.stdAddChar (u * (Y g - y0)) : ℂ) else 0) := by
      intro u
      by_cases hpu : p ∣ u.val
      · simp [hpu]
      · have hg : Nat.gcd u.val w ∈ w.divisors :=
          Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
        simp only [hpu, not_false_eq_true, true_and, ite_true]
        rw [Finset.sum_ite_eq w.divisors (Nat.gcd u.val w), ite_eq_left hg, hfaith u hpu, mul_assoc,
          ← AddChar.map_add_eq_mul]
        congr 2
        ring
    rw [Finset.sum_congr rfl fun u _ => h1 u, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun g hg => ?_
    by_cases hY0 : Y g = y0
    · rw [ite_eq_left hY0, hY0, sub_self, hℓ g hg]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [Finset.sum_boole]
    · rw [ite_eq_right hY0, hc g hg]
      refine sum_level_eq hm hpw hp1 g ?_ (sub_ne_zero.2 hY0)
      linear_combination (hY g hg).1 - (hY 1 h1d).1
  rw [hsplit, sum_filter_chi hm' hp.pos hpw' E y0, hpart2] at hF
  have hZ : (m : ℤ) * E y0 = ((p * w : ℕ) : ℤ) *
      (∑ y, if (p : ZMod m) * (y - y0) = 0 then E y else 0) +
      n * ∑ g ∈ w.divisors, (if Y g = y0 then (ℓ g : ℤ) else -(c g : ℤ)) := by
    have h : (((m : ℤ) * E y0 : ℤ) : ℂ) = ((((p * w : ℕ) : ℤ) *
        (∑ y, if (p : ZMod m) * (y - y0) = 0 then E y else 0) +
        n * ∑ g ∈ w.divisors, (if Y g = y0 then (ℓ g : ℤ) else -(c g : ℤ)) : ℤ) : ℂ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ite, Int.cast_natCast,
        Int.cast_neg, Int.cast_zero]
      linear_combination -hF
    exact_mod_cast h
  set S := w.divisors.filter (fun g => Y g = y0) with hS
  have hSsum : ∑ g ∈ w.divisors, (if Y g = y0 then (ℓ g : ℤ) else -(c g : ℤ)) =
      ∑ g ∈ w.divisors, (if g ∈ S then (ℓ g : ℤ) else -(c g : ℤ)) :=
    Finset.sum_congr rfl fun g hg => by simp only [hS, Finset.mem_filter, hg, true_and]
  have hdvd : ((p * w : ℕ) : ℤ) ∣
      n * ∑ g ∈ w.divisors, (if g ∈ S then (ℓ g : ℤ) else -(c g : ℤ)) := by
    rw [← hSsum]
    refine ⟨p * E y0 - ∑ y, (if (p : ZMod m) * (y - y0) = 0 then E y else 0), ?_⟩
    have hmZ : (m : ℤ) = p * ((p * w : ℕ) : ℤ) := by rw [hm']; push_cast; ring
    rw [hmZ] at hZ
    linear_combination -hZ
  have h1S : 1 ∈ S := Finset.mem_filter.2 ⟨h1d, rfl⟩
  have hSeq := hsub S (Finset.mem_powerset.2 (Finset.filter_subset _ _)) h1S hdvd
  intro g hg
  have : g ∈ S := hSeq ▸ hg
  exact (Finset.mem_filter.1 this).2

/-! ### A2 and the count A3 -/

/-- `p M − S² ≤ p² − 1` for values in `{0, ±1}` on a set of odd size `p`, `M = ∑ v²`, `S = ∑ v`. -/
theorem delta_le {ι : Type*} (s : Finset ι) (v : ι → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (hs : Odd s.card) :
    (s.card : ℤ) * ∑ i ∈ s, v i * v i - (∑ i ∈ s, v i) * (∑ i ∈ s, v i) ≤
      (s.card : ℤ) * s.card - 1 := by
  set M := ∑ i ∈ s, v i * v i with hM
  set S := ∑ i ∈ s, v i with hS
  have hMle : M ≤ s.card := by
    calc M ≤ ∑ _i ∈ s, (1 : ℤ) := Finset.sum_le_sum fun i _ => by
          rcases hv i with h | h | h <;> rw [h] <;> norm_num
      _ = s.card := by simp
  have hpar : (2 : ℤ) ∣ M - S := by
    rw [hM, hS, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => by rcases hv i with h | h | h <;> rw [h] <;> norm_num
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  obtain ⟨k, hk⟩ := hs
  have hc1 : (1 : ℤ) ≤ s.card := by rw [hk]; push_cast; omega
  rcases eq_or_lt_of_le hMle with h | h
  · have hS0 : S ≠ 0 := by
      rintro h0
      rw [h0, sub_zero, h, hk] at hpar
      push_cast at hpar
      omega
    have : 1 ≤ S * S := by
      rcases lt_or_gt_of_ne hS0 with h1 | h1 <;> nlinarith
    rw [h]
    nlinarith
  · have : M ≤ s.card - 1 := by omega
    nlinarith [mul_self_nonneg S]

/-- A2 and A3: if `χ_(u t)(f) = ζ^(u y₀) χ_u(f)` at every `u` with `p ∤ u` (`p y₀ = 0`), `T = t − 1`
has `T² = p T = T (m/p) = 0`, `T b₀ = m / p`, and `T x` generates `P` for `p ∤ x`, then a translate
of `f` is constant on the cosets of `P` off `p ∣ x`, and with values in `{0, ±1}`
`p (p − 1) n ≤ (m / p) (p² − 1)`. -/
theorem mul_le_of_confined {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (hf1 : ∀ h, f h = -1 ∨ f h = 0 ∨ f h = 1)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpm : p * p ∣ m) (t : (ZMod m)ˣ) {y0 : ZMod m}
    (hy0 : (p : ZMod m) * y0 = 0)
    (hrel : ∀ u : ZMod m, ¬ p ∣ u.val →
      Descent.chi (u * (t : ZMod m)) f = ZMod.stdAddChar (u * y0) * Descent.chi u f)
    {b0 : ZMod m} (hTT : ((t : ZMod m) - 1) * ((t : ZMod m) - 1) = 0)
    (hpT : (p : ZMod m) * ((t : ZMod m) - 1) = 0)
    (hTP : ((t : ZMod m) - 1) * ((m / p : ℕ) : ZMod m) = 0)
    (hb0 : ((t : ZMod m) - 1) * b0 = ((m / p : ℕ) : ZMod m))
    (hgen : ∀ x : ZMod m, ¬ p ∣ x.val → ∀ k ∈ range p, ∃ i ∈ range p,
      ((k * (m / p) : ℕ) : ZMod m) = (i : ZMod m) * (((t : ZMod m) - 1) * x))
    (hP : (univ.filter fun z : ZMod m => (p : ZMod m) * z = 0).card = p)
    (hA : (univ.filter fun x : ZMod m => p ∣ x.val).card = m / p) :
    (p : ℤ) * (p - 1) * n ≤ ((m / p : ℕ) : ℤ) * ((p : ℤ) * p - 1) := by
  classical
  have hpos := hp.pos
  have hpdvd : p ∣ m := (Dvd.intro p rfl).trans hpm
  have hpm' : p ∣ m / p := Nat.dvd_div_of_mul_dvd hpm
  set m' := m / p with hm'
  set T : ZMod m := (t : ZMod m) - 1 with hTdef
  have hmp : m = p * m' := (Nat.mul_div_cancel' hpdvd).symm
  have hmp' : m = m' * p := by rw [hmp, mul_comm]
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero fun h => NeZero.ne m (by rw [hmp, h, mul_zero])
  have hfaith : ∀ u : ZMod m, (m' : ZMod m) * u = 0 ↔ p ∣ u.val :=
    InertiaDescent.natCast_mul_eq_zero_iff hmp hm'0
  have hPmem : ∀ z : ZMod m, (p : ZMod m) * z = 0 ↔ m' ∣ z.val :=
    InertiaDescent.natCast_mul_eq_zero_iff hmp' hpos
  -- the translate `f' = f(· + b)` with `T b = y₀`
  obtain ⟨k, hk⟩ := (hPmem y0).1 hy0
  set b : ZMod m := (k : ZMod m) * b0 with hb
  have hTb : T * b = y0 := by
    rw [hb, ← ZMod.natCast_zmod_val y0, hk, Nat.cast_mul]
    linear_combination (k : ZMod m) * hb0
  set f' : ZMod m → ℤ := fun x => f (x + b) with hf'
  have hrel' : ∀ u : ZMod m, (m' : ZMod m) * u ≠ 0 →
      Descent.chi (u * (t : ZMod m)) f' = Descent.chi u f' := by
    intro u hu
    have hpu : ¬ p ∣ u.val := fun h => hu ((hfaith u).2 h)
    rw [hf', FieldDescent.chi_translate, FieldDescent.chi_translate, hrel u hpu, ← mul_assoc,
      ← AddChar.map_add_eq_mul]
    congr 2
    rw [← hTb, hTdef]
    ring
  -- `H = f'(t ·) − f'` has no character with `p ∤ u`, so it is `P`-periodic
  set H : ZMod m → ℤ := fun x => f' ((t : ZMod m) * x) - f' x with hH
  have hHchi : ∀ u : ZMod m, (m' : ZMod m) * u ≠ 0 → Descent.chi u H = 0 := by
    intro u hu
    have hu' : (m' : ZMod m) * (u * ((t⁻¹ : (ZMod m)ˣ) : ZMod m)) ≠ 0 := by
      intro h
      apply hu
      calc (m' : ZMod m) * u =
          (m' : ZMod m) * (u * ((t⁻¹ : (ZMod m)ˣ) : ZMod m)) * (t : ZMod m) := by
            rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one]
        _ = 0 := by rw [h, zero_mul]
    have h1 := hrel' _ hu'
    rw [mul_assoc, Units.inv_mul, mul_one] at h1
    rw [hH, CyclicSpectrum.chi_sub, KroneckerDescent.chi_comp_mul, ← h1, sub_self]
  have hper : ∀ z : ZMod m, (p : ZMod m) * z = 0 → ∀ x, H (x + z) = H x := by
    intro z hz x
    have hchi0 : ∀ u, Descent.chi u (fun x => H (x + z) - H x) = 0 := by
      intro u
      rw [CyclicSpectrum.chi_sub, FieldDescent.chi_translate]
      by_cases hu : (m' : ZMod m) * u = 0
      · have huz : u * z = 0 := by
          obtain ⟨a, ha⟩ := (hfaith u).1 hu
          rw [← ZMod.natCast_zmod_val u, ha, Nat.cast_mul]
          linear_combination (a : ZMod m) * hz
        rw [mul_neg, huz, neg_zero, AddChar.map_zero_eq_one, one_mul, sub_self]
      · rw [hHchi u hu, mul_zero, sub_zero]
    have h : H (x + z) - H x = 0 := InertiaDescent.eq_zero_of_chi hchi0 x
    linarith
  have htz : ∀ z : ZMod m, (p : ZMod m) * z = 0 → (t : ZMod m) * z = z := by
    intro z hz
    obtain ⟨a, ha⟩ := (hPmem z).1 hz
    have h0 : T * z = 0 := by
      rw [← ZMod.natCast_zmod_val z, ha, Nat.cast_mul]
      linear_combination (a : ZMod m) * hTP
    rw [hTdef] at h0
    linear_combination h0
  -- `f'` is constant on `x + P` when `p ∤ x`
  have hconst : ∀ x : ZMod m, ¬ p ∣ x.val → ∀ z : ZMod m, (p : ZMod m) * z = 0 →
      f' (x + z) = f' x := by
    intro x hx
    set z0 := T * x with hz0
    have hpz0 : (p : ZMod m) * z0 = 0 := by rw [hz0, ← mul_assoc, hpT, zero_mul]
    have hD : ∀ y, f' ((t : ZMod m) * y + z0) - f' ((t : ZMod m) * y) =
        f' (y + z0) - f' y := by
      intro y
      have h := hper z0 hpz0 y
      simp only [hH] at h
      rw [mul_add, htz z0 hpz0] at h
      linarith
    have hpow : ∀ i : ℕ, (t : ZMod m) ^ i * x = x + (i : ZMod m) * z0 := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, mul_comm ((t : ZMod m) ^ i), mul_assoc, ih, hz0]
        have ht : (t : ZMod m) = 1 + T := by rw [hTdef]; ring
        rw [ht]
        push_cast
        linear_combination ((i : ZMod m) * x) * hTT
    have hDi : ∀ i : ℕ, f' (x + (i : ZMod m) * z0 + z0) - f' (x + (i : ZMod m) * z0) =
        f' (x + z0) - f' x := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← hpow (i + 1), pow_succ', mul_assoc, hD, hpow i, ih]
    have htele : ∀ i : ℕ, f' (x + (i : ZMod m) * z0) = f' x + i * (f' (x + z0) - f' x) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have h := hDi i
        push_cast
        rw [show x + ((i : ZMod m) + 1) * z0 = x + (i : ZMod m) * z0 + z0 by ring]
        linear_combination h + ih
    have hD0 : f' (x + z0) - f' x = 0 := by
      have h := htele p
      rw [hpz0, add_zero] at h
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have h2 : (p : ℤ) * (f' (x + z0) - f' x) = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hp0
    intro z hz
    obtain ⟨a, ha⟩ := (hPmem z).1 hz
    have hak : a < p := by
      have h := ZMod.val_lt z
      rw [ha, hmp'] at h
      exact Nat.lt_of_mul_lt_mul_left h
    obtain ⟨i, -, hi⟩ := hgen x hx a (Finset.mem_range.2 hak)
    have hz' : z = (i : ZMod m) * z0 := by
      rw [hz0, ← hi, ← ZMod.natCast_zmod_val z, ha, Nat.mul_comm]
    rw [hz', htele i, hD0, mul_zero, add_zero]
  -- the count
  set P := univ.filter fun z : ZMod m => (p : ZMod m) * z = 0 with hPdef
  have hPm : ∀ z, z ∈ P ↔ (p : ZMod m) * z = 0 := fun z => by
    simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and]
  have hP0 : (0 : ZMod m) ∈ P := (hPm 0).2 (mul_zero _)
  have hPshift : ∀ z' ∈ P, ∀ F : ZMod m → ℤ, ∑ z ∈ P, F (z' + z) = ∑ z ∈ P, F z := by
    intro z' hz' F
    have hz'0 := (hPm z').1 hz'
    refine Finset.sum_nbij' (fun z => z' + z) (fun z => z - z') ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rw [hPm] at hz ⊢
      rw [mul_add, hz'0, hz, add_zero]
    · intro z hz
      rw [hPm] at hz ⊢
      rw [mul_sub, hz'0, hz, sub_zero]
    · intro z _
      simp
    · intro z _
      simp
    · intro z _
      rfl
  have hauto : ∀ z, ∑ x, f' x * f' (x + z) = (if z = 0 then (n : ℤ) else 0) + μ := by
    intro z
    rw [← hf z]
    exact Fintype.sum_equiv (Equiv.addRight b) _ _ fun x => by
      simp only [hf', Equiv.coe_addRight, add_right_comm]
  have hsq : ∑ x, f' x * f' x = n + μ := by
    have h := hauto 0
    simpa only [add_zero, ite_true] using h
  set Tx : ZMod m → ℤ := fun x => ∑ z ∈ P, f' x * (f' x - f' (x + z)) with hTx
  have hsumT : ∑ x, Tx x = ((p : ℤ) - 1) * n := by
    have h1 : ∑ x, Tx x = (p : ℤ) * ∑ x, f' x * f' x - ∑ x, ∑ z ∈ P, f' x * f' (x + z) := by
      simp only [hTx, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, hP, nsmul_eq_mul,
        Finset.mul_sum]
    rw [h1, hsq, Finset.sum_comm, Finset.sum_congr rfl fun z _ => hauto z,
      Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hP0, Finset.sum_const, hP,
      nsmul_eq_mul]
    ring
  have hT0 : ∀ x, ¬ p ∣ x.val → Tx x = 0 := by
    intro x hx
    exact Finset.sum_eq_zero fun z hz => by
      rw [hconst x hx z ((hPm z).1 hz), sub_self, mul_zero]
  have hdivshift : ∀ z' ∈ P, ∀ x : ZMod m, p ∣ (x + z').val ↔ p ∣ x.val := by
    intro z' hz' x
    have hz'p : p ∣ z'.val := hpm'.trans ((hPmem z').1 ((hPm z').1 hz'))
    rw [ZMod.val_add, Nat.dvd_mod_iff hpdvd]
    exact ⟨fun h => by simpa using Nat.dvd_sub h hz'p, fun h => dvd_add h hz'p⟩
  set I : ZMod m → ℤ := fun x => if p ∣ x.val then Tx x else 0 with hI
  have hTI : ∑ x, Tx x = ∑ x, I x := Finset.sum_congr rfl fun x _ => by
    simp only [hI]
    split_ifs with h
    · rfl
    · exact hT0 x h
  have hδ : ∀ x, ∑ z' ∈ P, Tx (x + z') ≤ (p : ℤ) * p - 1 := by
    intro x
    have hS : ∀ z' ∈ P, ∑ z ∈ P, f' (x + z' + z) = ∑ z ∈ P, f' (x + z) := by
      intro z' hz'
      have h := hPshift z' hz' (fun z => f' (x + z))
      simpa only [add_assoc] using h
    have h1 : ∑ z' ∈ P, Tx (x + z') = ∑ z' ∈ P, ((P.card : ℤ) * (f' (x + z') * f' (x + z')) -
        f' (x + z') * ∑ z ∈ P, f' (x + z)) := by
      refine Finset.sum_congr rfl fun z' hz' => ?_
      simp only [hTx, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, hS z' hz']
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have h := delta_le P (fun z => f' (x + z)) (fun z => hf1 _)
      (by rw [hP]; exact hp.odd_of_ne_two hp2)
    rw [hP] at h ⊢
    exact h
  have hmain : (p : ℤ) * ∑ x, I x ≤
      ∑ x : ZMod m, (if p ∣ x.val then (p : ℤ) * p - 1 else 0) := by
    have h2 : ∀ z' ∈ P, ∑ x, I x = ∑ x, (if p ∣ x.val then Tx (x + z') else 0) := by
      intro z' hz'
      exact (Fintype.sum_equiv (Equiv.addRight z')
        (fun x => if p ∣ x.val then Tx (x + z') else 0) I fun x => by
          simp only [hI, Equiv.coe_addRight, hdivshift z' hz' x]).symm
    have h1 : (p : ℤ) * ∑ x, I x =
        ∑ x, (if p ∣ x.val then ∑ z' ∈ P, Tx (x + z') else 0) := by
      calc (p : ℤ) * ∑ x, I x = ∑ _z' ∈ P, ∑ x, I x := by
            rw [Finset.sum_const, hP, nsmul_eq_mul]
        _ = ∑ z' ∈ P, ∑ x, (if p ∣ x.val then Tx (x + z') else 0) := Finset.sum_congr rfl h2
        _ = ∑ x, ∑ z' ∈ P, (if p ∣ x.val then Tx (x + z') else 0) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun x _ => by by_cases h : p ∣ x.val <;> simp [h]
    rw [h1]
    exact Finset.sum_le_sum fun x _ => by
      split_ifs
      · exact hδ x
      · exact le_refl 0
  have hcardA : ∑ x : ZMod m, (if p ∣ x.val then (p : ℤ) * p - 1 else 0) =
      (m' : ℤ) * ((p : ℤ) * p - 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, hA, nsmul_eq_mul]
  rw [← hTI, hsumT] at hmain
  calc (p : ℤ) * (p - 1) * n = p * ((p - 1) * n) := by ring
    _ ≤ _ := hmain.trans_eq hcardA

/-! ### Rows -/

/-- The level counts `(ℓ_g, c_g)` of `g` in a list of `(g, ℓ_g, c_g)`. -/
def lcOf (L : List (ℕ × ℕ × ℕ)) (g : ℕ) : ℕ × ℕ := (L.lookup g).getD (0, 0)

/-- The certificate of a row `ZMod m`, `k`, `λ`: `m = p² w`, `p` prime,
`gcd(p, 2w) = gcd(n, w) = 1`, `n = k − λ`; `t` a unit with `t^p = 1`, `∑_(l<p) t^l = p`,
`T = t − 1` with `T² = p T = T (m/p) = 0`, `T b₀ = m/p`; `κ` with `p² κ = w (1 − κ) = 0` and
`s g κ = κ` at each level; for each prime `r ∣ n` an entry `(r, a, e)` of `R` with `r^a ∣ m/g`,
`t ≡ r^e (mod m/g/r^a)` at each level; `T x` generates `P` for `p ∤ x`; `|P| = p`,
`#{p ∣ x} = m/p`; the level counts `L` and the subset check. All finite, for `decide +kernel`. -/
def ConfineCert (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ)
    (R L : List (ℕ × ℕ × ℕ)) : Prop :=
  m = p * p * w ∧ IsPrimeTD p ∧ Nat.Coprime p (2 * w) ∧ Nat.Coprime n w ∧ (k : ℤ) - lam = n ∧
    Nat.Coprime t m ∧ (t : ZMod m) ^ p = 1 ∧ ∑ l ∈ range p, (t : ZMod m) ^ l = p ∧
    ((t : ZMod m) - 1) * ((t : ZMod m) - 1) = 0 ∧ (p : ZMod m) * ((t : ZMod m) - 1) = 0 ∧
    ((t : ZMod m) - 1) * ((m / p : ℕ) : ZMod m) = 0 ∧
    ((t : ZMod m) - 1) * (b0 : ZMod m) = ((m / p : ℕ) : ZMod m) ∧
    ((p * p : ℕ) : ZMod m) * (κ : ZMod m) = 0 ∧ (w : ZMod m) * (1 - (κ : ZMod m)) = 0 ∧
    (∀ g ∈ w.divisors, ∃ s ∈ range m, (s : ZMod m) * g * κ = κ) ∧
    (∀ r ∈ range (n + 1), IsPrimeTD r → n % r = 0 → ∃ x ∈ R, x.1 = r ∧ ∀ g ∈ w.divisors,
      m / g % r ^ x.2.1 = 0 ∧
        t % m % (m / g) % (m / g / r ^ x.2.1) = r ^ x.2.2 % (m / g / r ^ x.2.1)) ∧
    (∀ x : ZMod m, ¬ p ∣ x.val → ∀ k ∈ range p, ∃ i ∈ range p,
      ((k * (m / p) : ℕ) : ZMod m) = (i : ZMod m) * (((t : ZMod m) - 1) * x)) ∧
    (univ.filter fun z : ZMod m => (p : ZMod m) * z = 0).card = p ∧
    (univ.filter fun x : ZMod m => p ∣ x.val).card = m / p ∧
    (∀ g ∈ w.divisors,
      (lcOf L g).1 = (univ.filter fun u : ZMod m => ¬ p ∣ u.val ∧ Nat.gcd u.val w = g).card ∧
      (lcOf L g).2 = (univ.filter fun u : ZMod m => p ∣ u.val ∧ Nat.gcd u.val w = g).card) ∧
    (∀ S ∈ w.divisors.powerset, 1 ∈ S →
      ((p * w : ℕ) : ℤ) ∣ n * ∑ g ∈ w.divisors,
        (if g ∈ S then ((lcOf L g).1 : ℤ) else -((lcOf L g).2 : ℤ)) → S = w.divisors)

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ) (R L : List (ℕ × ℕ × ℕ)) :
    Decidable (ConfineCert m k lam n p w t κ b0 R L) := by
  unfold ConfineCert; infer_instance

/-- A row the rule kills: a certificate and `(m/p)(p² − 1) < p (p − 1) n`. -/
def ConfineRow (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ)
    (R L : List (ℕ × ℕ × ℕ)) : Prop :=
  ConfineCert m k lam n p w t κ b0 R L ∧
    ((m / p : ℕ) : ℤ) * ((p : ℤ) * p - 1) < (p : ℤ) * (p - 1) * n

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ) (R L : List (ℕ × ℕ × ℕ)) :
    Decidable (ConfineRow m k lam n p w t κ b0 R L) := by
  unfold ConfineRow; infer_instance

/-- A row meeting `ConfineRow` has no SDS on `ZMod m`: A1 at every level (`exists_level`),
uniformity (`uniform`) and A2/A3 (`mul_le_of_confined`) bound `n`, against the last check. -/
theorem not_hasSDS_of_confineRow {m : ℕ} [NeZero m] {k : ℕ} {lam : ℤ} {n p w t κ b0 : ℕ}
    {R L : List (ℕ × ℕ × ℕ)} (h : ConfineRow m k lam n p w t κ b0 R L) :
    ¬ HasSDS (ZMod m) k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨⟨hm, hpT, hpw2, hnw, hn, htm, htp, hS, hTT, hpT', hTP, hb0, hqκ, hwκ, hs, hR, hgen,
    hP, hA, hLC, hsub⟩, hbound⟩ := h
  have hp := hpT.prime
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 w) hpw2
    norm_num at this
  have hpw : Nat.Coprime p w := Nat.Coprime.coprime_dvd_right (dvd_mul_left w 2) hpw2
  have hq : Nat.Coprime (p * p) (2 * w) := Nat.coprime_mul_iff_left.2 ⟨hpw2, hpw2⟩
  have hw0 : w ≠ 0 := fun h0 => NeZero.ne m (by rw [hm, h0, mul_zero])
  set f : ZMod m → ℤ := fun x => (D x : ℤ) with hfdef
  have hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + lam := by
    intro g
    by_cases hg : g = 0
    · subst hg
      rw [ite_eq_left rfl]
      simp only [hfdef, add_zero]
      have hk : ∑ x, (D x : ℤ) * D x = k := by
        rw [← hD.1, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases D x <;> simp
      rw [hk]
      linarith
    · rw [ite_eq_right hg, zero_add]
      exact hD.2 g hg
  have hf1 : ∀ h, f h = -1 ∨ f h = 0 ∨ f h = 1 := fun h => by
    simp only [hfdef]
    cases D h <;> simp
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hbound
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have h3 : (0 : ℤ) ≤ ((m / p : ℕ) : ℤ) := Int.natCast_nonneg _
    have h4 : (0 : ℤ) ≤ (p : ℤ) * p - 1 := by nlinarith
    have h5 := mul_nonneg h3 h4
    rw [Nat.cast_zero, mul_zero] at hbound
    linarith
  set tu : (ZMod m)ˣ := ZMod.unitOfCoprime t htm with htudef
  have htu : (tu : ZMod m) = t := ZMod.coe_unitOfCoprime t htm
  have hlev : ∀ g, ∃ y : ZMod m, g ∈ w.divisors → (p : ZMod m) * y = 0 ∧
      ∀ u : ZMod m, ¬ p ∣ u.val → Nat.gcd u.val w = g →
        Descent.chi (u * (tu : ZMod m)) f = ZMod.stdAddChar (u * y) * Descent.chi u f := by
    intro g
    by_cases hg : g ∈ w.divisors
    · have hgw := Nat.dvd_of_mem_divisors hg
      obtain ⟨s, -, hs'⟩ := hs g hg
      obtain ⟨y, hy⟩ := exists_level hn0 hf hp hm hq hpw2 tu (by rw [htu]; exact htp)
        (by rw [htu]; exact hS) hqκ hwκ hgw ⟨s, hs'⟩ fun r hr hrn => by
          obtain ⟨x, -, -, hx⟩ := hR r (Finset.mem_range.2 (Nat.lt_succ_of_le
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hrn))) (isPrimeTD_of_prime hr)
            (Nat.mod_eq_zero_of_dvd hrn)
          obtain ⟨h1, h2⟩ := hx g hg
          refine ⟨x.2.1, x.2.2, Nat.dvd_of_mod_eq_zero h1, ?_⟩
          rw [htu, ZMod.val_natCast]
          exact h2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h0 => absurd h0 hg⟩
  choose Y hY using hlev
  have hYall := uniform hf hp hm hpw (tu : ZMod m) Y hY (fun g => (lcOf L g).1)
    (fun g => (lcOf L g).2) (fun g hg => (hLC g hg).1) (fun g hg => (hLC g hg).2) hsub
  have h1d : 1 ∈ w.divisors := Nat.one_mem_divisors.2 hw0
  have hrel : ∀ u : ZMod m, ¬ p ∣ u.val →
      Descent.chi (u * (tu : ZMod m)) f = ZMod.stdAddChar (u * Y 1) * Descent.chi u f := by
    intro u hu
    have hg : Nat.gcd u.val w ∈ w.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
    rw [(hY _ hg).2 u hu rfl, hYall _ hg]
  have hpm : p * p ∣ m := Dvd.intro w hm.symm
  have key := mul_le_of_confined hf hf1 hp hp2 hpm tu (hY 1 h1d).1 hrel (b0 := (b0 : ZMod m))
    (by rw [htu]; exact hTT) (by rw [htu]; exact hpT') (by rw [htu]; exact hTP)
    (by rw [htu]; exact hb0) (by rw [htu]; exact hgen) hP hA
  linarith

end Confinement

end SignedDifferenceSets
