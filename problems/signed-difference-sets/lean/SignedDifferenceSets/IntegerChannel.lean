module

public import SignedDifferenceSets.Confinement

/-!
# Integer channels (B2/B3 of R78) on `ZMod (p w)`

Let `f : ZMod m → ℤ`, `m = p w`, `p` an odd prime prime to `w`, have autocorrelation
`n [g = 0] + μ`, and let `t ≡ 1 (mod w)` be a primitive root mod `p` in the decomposition group of
every prime over `n` on each `ZMod (m / g)`, `g ∣ w`. Write `U = {p z = 0}`, `V = {w z = 0}`.

* (levels, `exists_level_sign`) Kronecker descent at the level `g` (`level_rel`) and the orbit of
  `t` give `χ_(u t)(f) = σ_g ζ^(u y_g) χ_u(f)` there, `σ_g = ±1`, `p y_g = 0`, when
  `gcd(p − 1, 2w) = 2` (the twist of B3 becomes a sign constant on the level).
* (sign, `sign_pos`) on a class `u ≡ u_V (mod w)` with `4 u_V = 0`, `σ = −1` forces
  `n = p (A² + B²)`: the fibre sums over `V` of `f` weighted by `ζ^(u_V x) ∈ {±1, ±i}` satisfy
  `a(t x) + a(x) = 2 a(0)`, and Parseval gives the norm. B3's self-conjugacy step, elementary.
* (uniformity, `dvd_of_levels`) `E(x) = ∑_a f(a) f(t a − x)` is an integer function; at `x ∈ U`,
  `w ∣ n ∑_g σ_g (ℓ_g if y_g = x else −c_g)`; decided checks force all `σ_g = 1`, `y_g = y_1`.
* (B2 and the count, `fixed_of_rel`, `mul_le_of_fixed`) a translate `f'` has `f'(t x) = f'(x)`:
  on each coset of `U` it is `D` at the `V`-point and `Z` elsewhere, the coset adds
  `(p − 1)(D − Z)² ≤ 4 (p − 1)` to `∑ f'(x)(f'(x) − f'(x + z)) = (p − 1) n`, so `n ≤ 4 w`.

`not_hasSDS_of_channelRow` closes a row on `ZMod m` whose `ChannelRow` holds by `decide`.
Sources: R78 (B2 for `n = p^b` is Leung–Schmidt 2005, Thm B; B3 and the count: R78).
-/

@[expose] public section

open Finset ComplexConjugate

namespace SignedDifferenceSets

namespace IntegerChannel

variable {m : ℕ} [NeZero m]

/-! ### Characters -/

theorem chi_add (u : ZMod m) (f g : ZMod m → ℤ) :
    Descent.chi u (fun x => f x + g x) = Descent.chi u f + Descent.chi u g := by
  simp only [Descent.chi, Int.cast_add, add_mul, Finset.sum_add_distrib]

/-- `χ_(−u)(f) = conj χ_u(f)`. -/
theorem chi_neg_eq (u : ZMod m) (f : ZMod m → ℤ) :
    Descent.chi (-u) f = conj (Descent.chi u f) := by
  simp only [Descent.chi, map_sum, map_mul, map_intCast, ← AddChar.map_neg_eq_conj, neg_mul]

theorem chi_zero (f : ZMod m → ℤ) : Descent.chi 0 f = ((∑ x, f x : ℤ) : ℂ) := by
  simp [Descent.chi]

/-- Parseval, polarized: `∑_u χ_u(F) conj χ_u(F') = m ∑ F F'`. -/
theorem sum_chi_mul_conj_two (F F' : ZMod m → ℤ) :
    ∑ u, Descent.chi u F * conj (Descent.chi u F') =
      (m : ℂ) * ((∑ x, F x * F' x : ℤ) : ℂ) := by
  have h1 : ∀ u, Descent.chi u F * conj (Descent.chi u F') =
      ∑ x, ∑ y, ((F x * F' y : ℤ) : ℂ) * ZMod.stdAddChar (u * (x - y)) := by
    intro u
    rw [Descent.chi, Descent.chi, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul (starRingEnd ℂ), map_intCast, ← AddChar.map_neg_eq_conj]
    have hψ : (ZMod.stdAddChar (u * x) : ℂ) * ZMod.stdAddChar (-(u * y)) =
        ZMod.stdAddChar (u * (x - y)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [← hψ]
    push_cast
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : ZMod m, ∑ u, ∑ y, ((F x * F' y : ℤ) : ℂ) * ZMod.stdAddChar (u * (x - y)) =
      ∑ y, ((F x * F' y : ℤ) : ℂ) * ∑ u : ZMod m, ZMod.stdAddChar (u * (x - y)) := by
    intro x
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  simp only [h2, Descent.sum_stdAddChar_mul, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

/-! ### Fourth roots of unity -/

theorem eq_of_pow_four {z : ℂ} (h : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have h0 : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    linear_combination h - (z ^ 2 - 1) * Complex.I_sq
  rcases mul_eq_zero.1 h0 with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (sub_eq_zero.1 h3)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h3))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.1 h2)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h1)))

/-- The real part of a fourth root of unity, as an integer. -/
noncomputable def reW (z : ℂ) : ℤ := by
  classical exact if z = 1 then 1 else if z = -1 then -1 else 0

/-- The imaginary part of a fourth root of unity, as an integer. -/
noncomputable def imW (z : ℂ) : ℤ := by
  classical exact if z = Complex.I then 1 else if z = -Complex.I then -1 else 0

theorem reW_add_imW {z : ℂ} (h : z ^ 4 = 1) : (reW z : ℂ) + imW z * Complex.I = z := by
  classical
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  have h2 : (1 : ℂ) ≠ Complex.I := fun h => by
    have := congrArg Complex.im h
    simp at this
  have h3 : (1 : ℂ) ≠ -Complex.I := fun h => by
    have := congrArg Complex.re h
    simp at this
  have h4 : (-1 : ℂ) ≠ Complex.I := fun h => by
    have := congrArg Complex.re h
    simp at this
  have h5 : (-1 : ℂ) ≠ -Complex.I := fun h => by
    have := congrArg Complex.re h
    simp at this
  have h6 : Complex.I ≠ -Complex.I := fun h => by
    have := congrArg Complex.im h
    simp at this
    norm_num at this
  rcases eq_of_pow_four h with rfl | rfl | rfl | rfl
  · simp [reW, imW, h2, h3]
  · simp [reW, imW, h1.symm, h4, h5]
  · simp [reW, imW, h2.symm, h4.symm]
  · simp [reW, imW, h3.symm, h5.symm, h6.symm]

theorem conj_eq_reW_sub {z : ℂ} (h : z ^ 4 = 1) :
    conj z = (reW z : ℂ) - imW z * Complex.I := by
  have h1 := reW_add_imW h
  calc conj z = conj ((reW z : ℂ) + imW z * Complex.I) := by rw [h1]
    _ = _ := by
      simp only [map_add, map_mul, map_intCast, Complex.conj_I]
      ring

/-! ### Fibre sums over `V = {w z = 0}` -/

/-- The sums of `F` over the cosets of `V = {z : w z = 0}`. -/
def csumV (w : ℕ) (F : ZMod m → ℤ) (x : ZMod m) : ℤ :=
  ∑ z ∈ univ.filter (fun z : ZMod m => (w : ZMod m) * z = 0), F (x + z)

theorem chi_csumV {p w : ℕ} (hm : m = p * w) (hp : 0 < p) (hw : 0 < w) (F : ZMod m → ℤ)
    (u : ZMod m) :
    Descent.chi u (csumV w F) =
      (if (p : ZMod m) * u = 0 then (w : ℂ) else 0) * Descent.chi u F := by
  have h1 : Descent.chi u (csumV w F) =
      ∑ z ∈ univ.filter (fun z : ZMod m => (w : ZMod m) * z = 0),
        Descent.chi u (fun x => F (x + z)) :=
    CyclicSpectrum.chi_sum _ u (fun z x => F (x + z))
  rw [h1]
  simp only [FieldDescent.chi_translate]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_filter]
  have h2 := InertiaDescent.sum_stdAddChar_filter hm hp hw (-u)
  have h3 : ((p : ZMod m) * -u = 0) ↔ (p : ZMod m) * u = 0 := by
    rw [mul_neg, neg_eq_zero]
  simp only [h3] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · congr 1
    ring
  · rfl

theorem csumV_add {w : ℕ} (F : ZMod m → ℤ) (x : ZMod m) {z0 : ZMod m}
    (hz0 : (w : ZMod m) * z0 = 0) : csumV w F (x + z0) = csumV w F x := by
  unfold csumV
  refine Finset.sum_nbij' (fun z => z0 + z) (fun z => z - z0) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [mul_add, hz0, hz, add_zero]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [mul_sub, hz0, hz, sub_zero]
  · intro z _
    simp
  · intro z _
    simp
  · intro z _
    rw [add_assoc]

/-! ### Small facts on `ZMod (p w)` -/

/-- `u ≡ c (mod w)` gives `gcd(u, w) = gcd(c, w)`. -/
theorem gcd_val_eq_of {p w : ℕ} (hm : m = p * w) (hp : 0 < p) {u c : ZMod m}
    (h : (p : ZMod m) * (u - c) = 0) : Nat.gcd u.val w = Nat.gcd c.val w := by
  have hwm : w ∣ m := Dvd.intro_left p hm.symm
  have hm' : m = w * p := by rw [hm, mul_comm]
  have h1 := (InertiaDescent.natCast_mul_sub_eq_zero_iff hm' hp hwm u c).1 h
  have hv : ∀ x : ZMod m, (ZMod.castHom hwm (ZMod w) x).val = x.val % w := by
    intro x
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have h2 : u.val % w = c.val % w := by rw [← hv, ← hv, h1]
  calc Nat.gcd u.val w = Nat.gcd (u.val % w) w := by rw [Nat.gcd_comm, Nat.gcd_rec w u.val]
    _ = Nat.gcd (c.val % w) w := by rw [h2]
    _ = Nat.gcd c.val w := by rw [Nat.gcd_comm c.val w, Nat.gcd_rec w c.val]

omit [NeZero m] in
/-- `p z = 0` and `z ≠ 0` give `w z ≠ 0` (`gcd(p, w) = 1`). -/
theorem natCast_mul_ne_zero {p w : ℕ} (hpw : Nat.Coprime p w) {z : ZMod m}
    (hz : (p : ZMod m) * z = 0) (hz0 : z ≠ 0) : (w : ZMod m) * z ≠ 0 := by
  intro hwz
  obtain ⟨α, β, hαβ⟩ := Nat.isCoprime_iff_coprime.2 hpw
  apply hz0
  have h1 : ((α * p + β * w : ℤ) : ZMod m) = 1 := by rw [hαβ, Int.cast_one]
  push_cast at h1
  calc z = ((α : ZMod m) * p + β * w) * z := by rw [h1, one_mul]
    _ = 0 := by linear_combination (α : ZMod m) * hz + (β : ZMod m) * hwz

/-- `d' z = 0` in `ZMod (d d')` makes `z` a multiple of `d`. -/
theorem eq_natCast_mul {d d' : ℕ} (hm : m = d * d') (hd' : 0 < d') {z : ZMod m}
    (hz : (d' : ZMod m) * z = 0) : z = (d : ZMod m) * ((z.val / d : ℕ) : ZMod m) := by
  rw [← Nat.cast_mul, Nat.mul_div_cancel' ((InertiaDescent.natCast_mul_eq_zero_iff hm hd' z).1 hz),
    ZMod.natCast_zmod_val]

theorem autocorr_translate {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) (b : ZMod m) :
    ∀ g, ∑ h, f (h + b) * f (h + g + b) = (if g = 0 then (n : ℤ) else 0) + μ := by
  intro g
  rw [← hf g]
  exact Fintype.sum_equiv (Equiv.addRight b) _ _ fun x => by
    simp only [Equiv.coe_addRight, add_right_comm]

/-- A translate absorbs `ζ^(u y)` when `(t − 1) b = y`. -/
theorem chi_translate_rel {f : ZMod m → ℤ} {t u b y : ZMod m} {c : ℂ}
    (h : Descent.chi (u * t) f = c * ZMod.stdAddChar (u * y) * Descent.chi u f)
    (hb : (t - 1) * b = y) :
    Descent.chi (u * t) (fun x => f (x + b)) = c * Descent.chi u (fun x => f (x + b)) := by
  rw [FieldDescent.chi_translate, FieldDescent.chi_translate, h]
  have hψ : (ZMod.stdAddChar (u * t * -b) : ℂ) * ZMod.stdAddChar (u * y) =
      ZMod.stdAddChar (u * -b) := by
    rw [← AddChar.map_add_eq_mul, ← hb]
    congr 1
    ring
  linear_combination (c * Descent.chi u f) * hψ

/-! ### Levels -/

/-- The level `g ∣ w` (`m = p w`): Kronecker descent (`level_rel`) and the orbit of `t`
(`t^(p−1) = 1`, `∑ t^l = (p − 1)(1 − κ)`) give one sign `σ` and one `y` with `p y = 0` and
`χ_(u t)(f) = σ ζ^(u y) χ_u(f)` at every `u` with `p ∤ u`, `gcd(u, w) = g`; the part of the
descent's root of unity on `V` has order `2` at most (`gcd(p − 1, 2w) = 2`) and is constant on
the level. -/
theorem exists_level_sign {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ} (hn : n ≠ 0)
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    {p w : ℕ} (hp : p.Prime) (hm : m = p * w) (hpw : Nat.Coprime p w) (hpe : Even (p - 1))
    (hgcd : Nat.gcd (p - 1) (2 * w) = 2)
    (t : (ZMod m)ˣ) (htr : (t : ZMod m) ^ (p - 1) = 1) {κ : ZMod m}
    (hS : ∑ l ∈ range (p - 1), (t : ZMod m) ^ l = ((p - 1 : ℕ) : ZMod m) * (1 - κ))
    (hpκ : (p : ZMod m) * κ = 0) (hwκ : (w : ZMod m) * (1 - κ) = 0)
    {g : ℕ} (hg : g ∣ w)
    (hinert : ∀ r : ℕ, r.Prime → r ∣ n → ∃ a e : ℕ, r ^ a ∣ m / g ∧
      (t : ZMod m).val % (m / g) ≡ r ^ e [MOD m / g / r ^ a]) :
    ∃ (σ : ℤ) (y : ZMod m), (σ = 1 ∨ σ = -1) ∧ (p : ZMod m) * y = 0 ∧
      ∀ u : ZMod m, ¬ p ∣ u.val → Nat.gcd u.val w = g →
        Descent.chi (u * (t : ZMod m)) f = σ * ZMod.stdAddChar (u * y) * Descent.chi u f := by
  classical
  have hw0 : w ≠ 0 := fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hg0 : g ≠ 0 := fun h => hw0 (Nat.eq_zero_of_zero_dvd (h ▸ hg))
  obtain ⟨ε, j, hε, hrel⟩ := Confinement.level_rel hn hf hp one_pos (by rw [pow_one]; exact hm)
    t htr hg hinert
  set v : ZMod m := (j : ZMod m) * (1 - κ) with hv
  have hglt : g < m := by
    have h1 : g ≤ w := Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hg
    have h2 : 2 * w ≤ p * w := Nat.mul_le_mul_right w hp.two_le
    omega
  have hgv : ((g : ZMod m)).val = g := ZMod.val_natCast_of_lt hglt
  have hpg : ¬ p ∣ g := fun h =>
    hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (hpw.coprime_dvd_right hg) h)
  obtain ⟨-, horb⟩ := hrel (g : ZMod m) (by rwa [hgv]) (by rw [hgv]; exact Nat.gcd_eq_left hg)
  have hεp : ε ^ (p - 1) = 1 := by
    obtain ⟨k, hk⟩ := hpe
    rcases hε with rfl | rfl
    · exact one_pow _
    · rw [hk, ← two_mul, pow_mul]
      norm_num
  set B : ℂ := ZMod.stdAddChar ((g : ZMod m) * v) with hB
  have hBr : B ^ (p - 1) = 1 := by
    rw [hS, hεp, one_mul] at horb
    rw [hB, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← horb]
    congr 1
    rw [hv]
    ring
  have hBw : B ^ (2 * w) = 1 := by
    rw [hB, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    have h0 : ((2 * w : ℕ) : ZMod m) * ((g : ZMod m) * v) = 0 := by
      rw [hv]
      push_cast
      linear_combination (2 * (g : ZMod m) * j) * hwκ
    rw [h0, AddChar.map_zero_eq_one]
  have hB2 : B ^ 2 = 1 := by
    have := (pow_gcd_eq_one (a := B) (m := p - 1) (n := 2 * w)).2 ⟨hBr, hBw⟩
    rwa [hgcd] at this
  have hB1 : B = 1 ∨ B = -1 := by
    have h : (B - 1) * (B + 1) = 0 := by linear_combination hB2
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hconst : ∀ u : ZMod m, ¬ p ∣ u.val → Nat.gcd u.val w = g →
      (ZMod.stdAddChar (u * v) : ℂ) = B := by
    intro u _ hgu
    set x0 := u.val / g with hx0
    have hux : u.val = g * x0 :=
      (Nat.mul_div_cancel' (hgu ▸ Nat.gcd_dvd_left u.val w)).symm
    have hu : u = (x0 : ZMod m) * (g : ZMod m) := by
      rw [← Nat.cast_mul, mul_comm, ← hux, ZMod.natCast_zmod_val]
    have hcop1 : Nat.Coprime x0 (w / g) := by
      have := Nat.coprime_div_gcd_div_gcd (m := u.val) (n := w)
        (by rw [hgu]; exact Nat.pos_of_ne_zero hg0)
      rwa [hgu] at this
    have hζ : (ZMod.stdAddChar (u * v) : ℂ) = B ^ x0 := by
      rw [hB, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hu, mul_assoc]
    rcases hB1 with h1 | h1
    · rw [hζ, h1, one_pow]
    · have hwg : B ^ (w / g) = 1 := by
        rw [hB, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
        have h0 : ((w / g : ℕ) : ZMod m) * ((g : ZMod m) * v) = 0 := by
          rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hg, hv]
          linear_combination (j : ZMod m) * hwκ
        rw [h0, AddChar.map_zero_eq_one]
      rw [h1] at hwg
      have hev : Even (w / g) := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rw [hodd.neg_one_pow] at hwg
        norm_num at hwg
      have hx0' : Odd x0 := by
        by_contra hx
        rw [Nat.not_odd_iff_even] at hx
        have h2 : 2 ∣ Nat.gcd x0 (w / g) :=
          Nat.dvd_gcd (even_iff_two_dvd.1 hx) (even_iff_two_dvd.1 hev)
        rw [Nat.Coprime.gcd_eq_one hcop1] at h2
        norm_num at h2
      rw [hζ, h1, hx0'.neg_one_pow]
  have hεB : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ε * B = σ := by
    rcases hε with rfl | rfl <;> rcases hB1 with h | h <;> rw [h]
    · exact ⟨1, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
    · exact ⟨1, Or.inl rfl, by norm_num⟩
  obtain ⟨σ, hσ, hσeq⟩ := hεB
  refine ⟨σ, κ * (j : ZMod m), hσ, by rw [← mul_assoc, hpκ, zero_mul], fun u hpu hgu => ?_⟩
  obtain ⟨h1, -⟩ := hrel u hpu hgu
  rw [h1]
  have hsplit : (ZMod.stdAddChar (u * (j : ZMod m)) : ℂ) =
      ZMod.stdAddChar (u * v) * ZMod.stdAddChar (u * (κ * (j : ZMod m))) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    rw [hv]
    ring
  rw [hsplit, hconst u hpu hgu, ← hσeq]
  ring

/-! ### The sign: B3 on a class of `4`-torsion -/

/-- If `χ_(u t)(f) = −χ_u(f)` on the class `u ≡ u_V (mod w)` of faithful `u`, `4 u_V = 0`, then
`n = p (A² + B²)`. -/
theorem sign_pos {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    {p w : ℕ} (hm : m = p * w) (hp1 : 1 < p) (hw : 0 < w) (hpw : Nat.Coprime p w)
    (t : (ZMod m)ˣ) (htV : ∀ z : ZMod m, (w : ZMod m) * z = 0 → (t : ZMod m) * z = z)
    (hgen : ∀ x : ZMod m, (w : ZMod m) * x ≠ 0 → ∃ i : ℕ,
      (w : ZMod m) * x = (w : ZMod m) * (t : ZMod m) ^ i)
    (hP : (univ.filter fun z : ZMod m => (p : ZMod m) * z = 0).card = p)
    (hV : (univ.filter fun z : ZMod m => (w : ZMod m) * z = 0).card = w)
    {uV : ZMod m} (h4 : (4 : ZMod m) * uV = 0) (hwV : (w : ZMod m) * uV = 0)
    (hrel : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 → (p : ZMod m) * (u - uV) = 0 →
      Descent.chi (u * (t : ZMod m)) f = -Descent.chi u f) :
    ∃ A B : ℤ, (n : ℤ) = p * (A ^ 2 + B ^ 2) := by
  classical
  have hp : 0 < p := by omega
  have hrel' : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 → (p : ZMod m) * (u + uV) = 0 →
      Descent.chi (u * (t : ZMod m)) f = -Descent.chi u f := by
    intro u hu hpu
    have h := hrel (-u) (by rwa [mul_neg, neg_ne_zero])
      (by rw [show -u - uV = -(u + uV) by ring, mul_neg, hpu, neg_zero])
    rw [neg_mul, chi_neg_eq, chi_neg_eq] at h
    have h2 := congrArg conj h
    simpa using h2
  -- weights `e(x) = ζ^(u_V x) ∈ {±1, ±i}`
  set e : ZMod m → ℂ := fun x => ZMod.stdAddChar (uV * x) with he
  have he4 : ∀ x, e x ^ 4 = 1 := by
    intro x
    simp only [he]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [h4, zero_mul, AddChar.map_zero_eq_one]
  set R : ZMod m → ℤ := fun x => f x * reW (e x) with hR
  set Q : ZMod m → ℤ := fun x => f x * imW (e x) with hQ
  have hRQ : ∀ v, Descent.chi v R + Complex.I * Descent.chi v Q = Descent.chi (v + uV) f := by
    intro v
    simp only [Descent.chi, hR, hQ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := reW_add_imW (he4 x)
    have h2 : (ZMod.stdAddChar ((v + uV) * x) : ℂ) = e x * ZMod.stdAddChar (v * x) := by
      simp only [he]
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [h2]
    conv_rhs => rw [← h1]
    push_cast
    ring
  have hRQ' : ∀ v, Descent.chi v R - Complex.I * Descent.chi v Q = Descent.chi (v - uV) f := by
    intro v
    simp only [Descent.chi, hR, hQ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := conj_eq_reW_sub (he4 x)
    have h2 : (ZMod.stdAddChar ((v - uV) * x) : ℂ) = conj (e x) * ZMod.stdAddChar (v * x) := by
      simp only [he]
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [h2, h1]
    push_cast
    ring
  obtain ⟨ti, hti⟩ : ∃ ti : ZMod m, ti = ((t⁻¹ : (ZMod m)ˣ) : ZMod m) := ⟨_, rfl⟩
  have htit : ti * (t : ZMod m) = 1 := by rw [hti]; exact Units.inv_mul t
  have htuV : uV * (t : ZMod m) = uV := by rw [mul_comm]; exact htV uV hwV
  -- the sign relation on the `R`, `Q` characters with `p v = 0`
  have hflip : ∀ v : ZMod m, (p : ZMod m) * v = 0 → v ≠ 0 →
      Descent.chi (v * ti) R = -Descent.chi v R ∧ Descent.chi (v * ti) Q = -Descent.chi v Q := by
    intro v hv hv0
    have hwv := natCast_mul_ne_zero hpw hv hv0
    have hwvt : (w : ZMod m) * (v * ti) ≠ 0 := by
      intro h
      apply hwv
      calc (w : ZMod m) * v = (w : ZMod m) * (v * ti) * t := by
            rw [mul_assoc, mul_assoc, htit, mul_one]
        _ = 0 := by rw [h, zero_mul]
    have hpvt : (p : ZMod m) * (v * ti) = 0 := by rw [← mul_assoc, hv, zero_mul]
    have hA := hrel (v * ti + uV) (by rwa [mul_add, hwV, add_zero])
      (by rw [add_sub_cancel_right]; exact hpvt)
    have hB := hrel' (v * ti - uV) (by rwa [mul_sub, hwV, sub_zero])
      (by rw [sub_add_cancel]; exact hpvt)
    have e1 : (v * ti + uV) * (t : ZMod m) = v + uV := by
      linear_combination v * htit + htuV
    have e2 : (v * ti - uV) * (t : ZMod m) = v - uV := by
      linear_combination v * htit - htuV
    rw [e1] at hA
    rw [e2] at hB
    constructor
    · linear_combination (1 / 2 : ℂ) * (hRQ (v * ti) + hRQ' (v * ti) + hRQ v + hRQ' v + hA + hB)
    · linear_combination (-Complex.I / 2) *
        (hRQ (v * ti) - hRQ' (v * ti) + hRQ v - hRQ' v + hA - hB) +
        (Descent.chi (v * ti) Q + Descent.chi v Q) * Complex.I_sq
  -- the fibre sums `a`, `b` satisfy `a(t x) + a(x) = 2 a(0)`
  have hfix : ∀ F : ZMod m → ℤ, (∀ v : ZMod m, (p : ZMod m) * v = 0 → v ≠ 0 →
      Descent.chi (v * ti) F = -Descent.chi v F) →
      ∀ x, csumV w F ((t : ZMod m) * x) + csumV w F x = 2 * csumV w F 0 := by
    intro F hF x
    set c := csumV w F with hc
    set G : ZMod m → ℤ := fun y => c ((t : ZMod m) * y) + c y with hG
    have hGchi : ∀ u : ZMod m, u ≠ 0 → Descent.chi u G = 0 := by
      intro u hu
      have h1 : Descent.chi u G = Descent.chi (u * ti) c + Descent.chi u c := by
        rw [hG, chi_add, KroneckerDescent.chi_comp_mul, ← hti]
      rw [h1, hc, chi_csumV hm hp hw, chi_csumV hm hp hw]
      by_cases hpu : (p : ZMod m) * u = 0
      · have hput : (p : ZMod m) * (u * ti) = 0 := by rw [← mul_assoc, hpu, zero_mul]
        rw [ite_eq_left hput, ite_eq_left hpu, hF u hpu hu]
        ring
      · have hput : ¬ (p : ZMod m) * (u * ti) = 0 := by
          intro h
          apply hpu
          calc (p : ZMod m) * u = (p : ZMod m) * (u * ti) * t := by
                rw [mul_assoc, mul_assoc, htit, mul_one]
            _ = 0 := by rw [h, zero_mul]
        rw [ite_eq_right hput, ite_eq_right hpu]
        ring
    have hconst : ∀ y, G y = G 0 := by
      intro y
      have h0 : ∀ u, Descent.chi u (fun x => G (x + y) - G x) = 0 := by
        intro u
        rw [CyclicSpectrum.chi_sub, FieldDescent.chi_translate]
        by_cases hu : u = 0
        · rw [hu, zero_mul, AddChar.map_zero_eq_one, one_mul, sub_self]
        · rw [hGchi u hu, mul_zero, sub_zero]
      have h := InertiaDescent.eq_zero_of_chi h0 0
      simp only [zero_add] at h
      linarith
    have h := hconst x
    simp only [hG, mul_zero] at h
    linarith
  set a := csumV w R with ha
  set b := csumV w Q with hb
  have hafix := hfix R fun v hv hv0 => (hflip v hv hv0).1
  have hbfix := hfix Q fun v hv hv0 => (hflip v hv hv0).2
  -- sums
  have hperm : ∀ F : ZMod m → ℤ, ∑ x, F ((t : ZMod m) * x) = ∑ x, F x := fun F =>
    Fintype.sum_bijective (fun x => (t : ZMod m) * x) (Units.mulLeft_bijective t) _ _
      fun _ => rfl
  have hcard : (Fintype.card (ZMod m) : ℤ) = m := by rw [ZMod.card]
  have hsum1 : ∀ F : ZMod m → ℤ, (∀ x, F ((t : ZMod m) * x) + F x = 2 * F 0) →
      ∑ x, F x = m * F 0 := by
    intro F hF
    have h := Finset.sum_congr rfl fun x (_ : x ∈ (univ : Finset (ZMod m))) => hF x
    rw [Finset.sum_add_distrib, hperm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ZMod.card] at h
    linarith
  have hsa := hsum1 a hafix
  have hsb := hsum1 b hbfix
  -- Parseval for `a + i b`
  have hpars : (m : ℤ) * ∑ x, (a x * a x + b x * b x) =
      (∑ x, a x) ^ 2 + (∑ x, b x) ^ 2 + ((p : ℤ) - 1) * w ^ 2 * n := by
    have hL : ∑ u, (Descent.chi u a + Complex.I * Descent.chi u b) *
        conj (Descent.chi u a + Complex.I * Descent.chi u b) =
        (m : ℂ) * ((∑ x, (a x * a x + b x * b x) : ℤ) : ℂ) := by
      have h1 : ∀ u, (Descent.chi u a + Complex.I * Descent.chi u b) *
          conj (Descent.chi u a + Complex.I * Descent.chi u b) =
          Descent.chi u a * conj (Descent.chi u a) + Descent.chi u b * conj (Descent.chi u b) +
          Complex.I * (Descent.chi u b * conj (Descent.chi u a) -
            Descent.chi u a * conj (Descent.chi u b)) := by
        intro u
        simp only [map_add, map_mul, Complex.conj_I]
        linear_combination (-(Descent.chi u b * conj (Descent.chi u b))) * Complex.I_sq
      simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_chi_mul_conj_two]
      have h2 : ∑ x, b x * a x = ∑ x, a x * b x := Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [h2]
      push_cast
      ring
    have hterm : ∀ u : ZMod m, (Descent.chi u a + Complex.I * Descent.chi u b) *
        conj (Descent.chi u a + Complex.I * Descent.chi u b) =
        (if u = 0 then (((∑ x, a x) ^ 2 + (∑ x, b x) ^ 2 : ℤ) : ℂ) else 0) +
        ((if (p : ZMod m) * u = 0 then ((w ^ 2 * n : ℤ) : ℂ) else 0) -
          (if u = 0 then ((w ^ 2 * n : ℤ) : ℂ) else 0)) := by
      intro u
      by_cases hu : u = 0
      · subst hu
        rw [ite_eq_left rfl, ite_eq_left (mul_zero _), ite_eq_left rfl, sub_self, add_zero,
          chi_zero, chi_zero]
        simp only [map_add, map_mul, map_intCast, Complex.conj_I, Int.cast_add, Int.cast_pow]
        linear_combination (-((∑ x, b x : ℤ) : ℂ) ^ 2) * Complex.I_sq
      · rw [ite_eq_right hu, ite_eq_right hu, zero_add, sub_zero]
        rw [ha, hb, chi_csumV hm hp hw, chi_csumV hm hp hw]
        by_cases hpu : (p : ZMod m) * u = 0
        · rw [ite_eq_left hpu, ite_eq_left hpu]
          have h1 : (w : ℂ) * Descent.chi u R + Complex.I * ((w : ℂ) * Descent.chi u Q) =
              w * Descent.chi (u + uV) f := by rw [← hRQ u]; ring
          rw [h1]
          have hne : u + uV ≠ 0 := by
            intro h0
            apply natCast_mul_ne_zero hpw hpu hu
            have : (w : ZMod m) * (u + uV) = 0 := by rw [h0, mul_zero]
            rwa [mul_add, hwV, add_zero] at this
          have h2 := Descent.chi_mul_conj_eq hf hne
          simp only [map_mul, map_natCast]
          push_cast
          linear_combination ((w : ℂ) * w) * h2
        · rw [ite_eq_right hpu, ite_eq_right hpu]
          simp
    have hR2 : ∑ u, (Descent.chi u a + Complex.I * Descent.chi u b) *
        conj (Descent.chi u a + Complex.I * Descent.chi u b) =
        (((∑ x, a x) ^ 2 + (∑ x, b x) ^ 2 + ((p : ℤ) - 1) * w ^ 2 * n : ℤ) : ℂ) := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, hP, nsmul_eq_mul]
      push_cast
      ring
    rw [hL] at hR2
    exact_mod_cast hR2
  -- the norm `N(x) = (a x − a 0)² + (b x − b 0)²`
  set N : ZMod m → ℤ := fun x => (a x - a 0) ^ 2 + (b x - b 0) ^ 2 with hN
  have hNV : ∀ x, (w : ZMod m) * x = 0 → N x = 0 := by
    intro x hx
    have h1 : a x = a 0 := by
      have := csumV_add R 0 hx
      rwa [zero_add] at this
    have h2 : b x = b 0 := by
      have := csumV_add Q 0 hx
      rwa [zero_add] at this
    simp only [hN, h1, h2, sub_self]
    ring
  have hNt : ∀ x, N ((t : ZMod m) * x) = N x := by
    intro x
    have h1 := hafix x
    have h2 := hbfix x
    simp only [hN]
    have h3 : a ((t : ZMod m) * x) - a 0 = -(a x - a 0) := by linarith
    have h4 : b ((t : ZMod m) * x) - b 0 = -(b x - b 0) := by linarith
    rw [h3, h4]
    ring
  have hNadd : ∀ x z, (w : ZMod m) * z = 0 → N (x + z) = N x := by
    intro x z hz
    simp only [hN, ha, hb, csumV_add R x hz, csumV_add Q x hz]
  have hNpow : ∀ i : ℕ, N ((t : ZMod m) ^ i) = N 1 := by
    intro i
    induction i with
    | zero => rw [pow_zero]
    | succ i ih => rw [pow_succ', hNt, ih]
  have hN1 : ∀ x, (w : ZMod m) * x ≠ 0 → N x = N 1 := by
    intro x hx
    obtain ⟨i, hi⟩ := hgen x hx
    have hz : (w : ZMod m) * (x - (t : ZMod m) ^ i) = 0 := by rw [mul_sub, hi, sub_self]
    have := hNadd ((t : ZMod m) ^ i) _ hz
    rw [add_sub_cancel] at this
    rw [this, hNpow]
  have hsumN : ∑ x, N x = ((m : ℤ) - w) * N 1 := by
    have h1 : ∀ x, N x = if (w : ZMod m) * x = 0 then 0 else N 1 := by
      intro x
      split_ifs with h
      · exact hNV x h
      · exact hN1 x h
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, nsmul_eq_mul]
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod m)))
      (fun x : ZMod m => (w : ZMod m) * x = 0)
    rw [hV, Finset.card_univ, ZMod.card] at h2
    have h3 : ((univ.filter fun x : ZMod m => ¬ (w : ZMod m) * x = 0).card : ℤ) = m - w := by
      have : (univ.filter fun x : ZMod m => ¬ (w : ZMod m) * x = 0).card = m - w := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [h3]
  have hsumN' : ∑ x, N x = ∑ x, (a x * a x + b x * b x) - m * (a 0 ^ 2 + b 0 ^ 2) := by
    simp only [hN]
    have h1 : ∀ x, (a x - a 0) ^ 2 + (b x - b 0) ^ 2 = (a x * a x + b x * b x) -
        2 * a 0 * a x - 2 * b 0 * b x + (a 0 ^ 2 + b 0 ^ 2) := fun x => by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsa, hsb,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  refine ⟨a 1 - a 0, b 1 - b 0, ?_⟩
  have hmZ : (m : ℤ) = p * w := by rw [hm]; push_cast; ring
  have hkey : (m : ℤ) * (((m : ℤ) - w) * N 1) = ((p : ℤ) - 1) * w ^ 2 * n := by
    rw [← hsumN, hsumN', hsa, hsb] at *
    linear_combination hpars
  rw [hmZ] at hkey
  have hpw0 : ((p : ℤ) - 1) * w ^ 2 ≠ 0 := by
    have h1 : (1 : ℤ) < p := by exact_mod_cast hp1
    have h2 : (0 : ℤ) < w := by exact_mod_cast hw
    positivity
  have h5 : ((p : ℤ) - 1) * w ^ 2 * (p * N 1 - n) = 0 := by linear_combination hkey
  have h6 := (mul_eq_zero.1 h5).resolve_left hpw0
  simp only [hN] at h6
  linear_combination -h6

/-! ### Uniformity across the levels -/

/-- Over `u` with `p ∤ u` and `gcd(u, w) = g`, `∑ ζ^(u z) = −c_g` for `z ≠ 0` with `p z = 0`
(`m = p w`; shifting by `w` kills the sum over all `u` of the level). -/
theorem sum_level_eq {p w : ℕ} (hm : m = p * w) (hpw : Nat.Coprime p w) (hp1 : 1 < p)
    (g : ℕ) {z : ZMod m} (hz : (p : ZMod m) * z = 0) (hz0 : z ≠ 0) :
    ∑ u : ZMod m, (if ¬ p ∣ u.val ∧ Nat.gcd u.val w = g then
      (ZMod.stdAddChar (u * z) : ℂ) else 0) =
      -((univ.filter fun u : ZMod m => p ∣ u.val ∧ Nat.gcd u.val w = g).card : ℂ) := by
  classical
  have hw0 : w ≠ 0 := fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hwm : w ∣ m := Dvd.intro_left p hm.symm
  have hwlt : w < m := by
    have h2 : 2 * w ≤ p * w := Nat.mul_le_mul_right w hp1
    have := Nat.pos_of_ne_zero hw0
    omega
  have hshift : ∀ u : ZMod m, Nat.gcd (u + (w : ZMod m)).val w = Nat.gcd u.val w := by
    intro u
    rw [ZMod.val_add, ZMod.val_natCast_of_lt hwlt, Nat.gcd_comm, Nat.gcd_rec,
      Nat.mod_mod_of_dvd _ hwm, Nat.add_mod_right, ← Nat.gcd_rec, Nat.gcd_comm]
  have hwz : (w : ZMod m) * z ≠ 0 := natCast_mul_ne_zero hpw hz hz0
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

/-- Integrality of `E(x) = ∑_a f(a) f(t a − x)` at `x ∈ U`: if every level `g ∣ w` has
`χ_(u t)(f) = σ_g ζ^(u Y_g) χ_u(f)` (`p Y_g = 0`), then
`w ∣ n ∑_g σ_g (ℓ_g if Y_g = x else −c_g)`. -/
theorem dvd_of_levels {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    {p w : ℕ} (hp1 : 1 < p) (hm : m = p * w) (hpw : Nat.Coprime p w) (t : ZMod m)
    (σ : ℕ → ℤ) (Y : ℕ → ZMod m)
    (hY : ∀ g ∈ w.divisors, (p : ZMod m) * Y g = 0 ∧ ∀ u : ZMod m, ¬ p ∣ u.val →
      Nat.gcd u.val w = g →
        Descent.chi (u * t) f = σ g * ZMod.stdAddChar (u * Y g) * Descent.chi u f)
    (ℓ c : ℕ → ℕ)
    (hℓ : ∀ g ∈ w.divisors,
      ℓ g = (univ.filter fun u : ZMod m => ¬ p ∣ u.val ∧ Nat.gcd u.val w = g).card)
    (hc : ∀ g ∈ w.divisors,
      c g = (univ.filter fun u : ZMod m => p ∣ u.val ∧ Nat.gcd u.val w = g).card)
    {x : ZMod m} (hx : (p : ZMod m) * x = 0) :
    ((w : ℕ) : ℤ) ∣ n * ∑ g ∈ w.divisors, σ g * (if Y g = x then (ℓ g : ℤ) else -(c g : ℤ)) := by
  classical
  have hw0 : w ≠ 0 := fun h => NeZero.ne m (by rw [hm, h, mul_zero])
  have hw : 0 < w := Nat.pos_of_ne_zero hw0
  have hp : 0 < p := by omega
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
      Descent.chi u E = (n : ℂ) * (σ (Nat.gcd u.val w) *
        ZMod.stdAddChar (u * Y (Nat.gcd u.val w))) := by
    intro u hpu
    have hg : Nat.gcd u.val w ∈ w.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
    have hu0 : u ≠ 0 := fun h => hpu (by rw [h, ZMod.val_zero]; exact dvd_zero p)
    rw [hE, (hY _ hg).2 u hpu rfl, mul_assoc, Descent.chi_mul_conj_eq hf hu0]
    push_cast
    ring
  have hF := KroneckerDescent.sum_chi_mul_stdAddChar E x
  have hsplit : ∑ u, Descent.chi u E * ZMod.stdAddChar (-(u * x)) =
      ∑ u, (if (w : ZMod m) * u = 0 then
        Descent.chi u E * ZMod.stdAddChar (-(u * x)) else 0) +
      ∑ u, (if ¬ p ∣ u.val then Descent.chi u E * ZMod.stdAddChar (-(u * x)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := InertiaDescent.natCast_mul_eq_zero_iff hm hw u
    by_cases hpu : p ∣ u.val
    · rw [ite_eq_left (this.2 hpu), ite_eq_right (not_not.2 hpu), add_zero]
    · rw [ite_eq_right (mt this.1 hpu), ite_eq_left hpu, zero_add]
  have hpart2 : ∑ u, (if ¬ p ∣ u.val then
      Descent.chi u E * ZMod.stdAddChar (-(u * x)) else 0) =
      (n : ℂ) * ∑ g ∈ w.divisors, (σ g : ℂ) * (if Y g = x then (ℓ g : ℂ) else -(c g : ℂ)) := by
    have h1 : ∀ u : ZMod m, (if ¬ p ∣ u.val then
        Descent.chi u E * ZMod.stdAddChar (-(u * x)) else 0) =
        (n : ℂ) * ∑ g ∈ w.divisors, (if ¬ p ∣ u.val ∧ Nat.gcd u.val w = g then
          (σ g : ℂ) * ZMod.stdAddChar (u * (Y g - x)) else 0) := by
      intro u
      by_cases hpu : p ∣ u.val
      · simp [hpu]
      · have hg : Nat.gcd u.val w ∈ w.divisors :=
          Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
        simp only [hpu, not_false_eq_true, true_and, ite_true]
        rw [Finset.sum_ite_eq w.divisors (Nat.gcd u.val w), ite_eq_left hg, hfaith u hpu]
        have hψ : (ZMod.stdAddChar (u * Y (Nat.gcd u.val w)) : ℂ) *
            ZMod.stdAddChar (-(u * x)) = ZMod.stdAddChar (u * (Y (Nat.gcd u.val w) - x)) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        rw [← hψ]
        ring
    rw [Finset.sum_congr rfl fun u _ => h1 u, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun g hg => ?_
    have h2 : ∑ u : ZMod m, (if ¬ p ∣ u.val ∧ Nat.gcd u.val w = g then
        (σ g : ℂ) * ZMod.stdAddChar (u * (Y g - x)) else 0) =
        (σ g : ℂ) * ∑ u : ZMod m, (if ¬ p ∣ u.val ∧ Nat.gcd u.val w = g then
          (ZMod.stdAddChar (u * (Y g - x)) : ℂ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [h2]
    congr 1
    by_cases hY0 : Y g = x
    · rw [ite_eq_left hY0, hY0, sub_self, hℓ g hg]
      simp only [mul_zero, AddChar.map_zero_eq_one]
      rw [Finset.sum_boole]
    · rw [ite_eq_right hY0, hc g hg]
      refine sum_level_eq hm hpw hp1 g ?_ (sub_ne_zero.2 hY0)
      linear_combination (hY g hg).1 - hx
  rw [hsplit, Confinement.sum_filter_chi hm hp hw E x, hpart2] at hF
  have hZ : (m : ℤ) * E x = ((w : ℕ) : ℤ) *
      (∑ y, if (p : ZMod m) * (y - x) = 0 then E y else 0) +
      n * ∑ g ∈ w.divisors, σ g * (if Y g = x then (ℓ g : ℤ) else -(c g : ℤ)) := by
    have h : (((m : ℤ) * E x : ℤ) : ℂ) = (((((w : ℕ) : ℤ) *
        (∑ y, if (p : ZMod m) * (y - x) = 0 then E y else 0) +
        n * ∑ g ∈ w.divisors, σ g * (if Y g = x then (ℓ g : ℤ) else -(c g : ℤ))) : ℤ) : ℂ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_ite, Int.cast_natCast,
        Int.cast_neg, Int.cast_zero]
      linear_combination -hF
    exact_mod_cast h
  refine ⟨p * E x - ∑ y, (if (p : ZMod m) * (y - x) = 0 then E y else 0), ?_⟩
  have hmZ : (m : ℤ) = p * w := by rw [hm]; push_cast; ring
  rw [hmZ] at hZ
  linear_combination -hZ

/-! ### B2 and the count -/

/-- If `χ_(u t)(f) = χ_u(f)` at every faithful `u` (`w u ≠ 0`) and `t` fixes `V`, then
`f(t x) = f(x)`: `f(t ·) − f` is `U`-periodic and vanishes on `V`. -/
theorem fixed_of_rel {f : ZMod m → ℤ} {p w : ℕ} (hm : m = p * w) (hw : 0 < w)
    (t : (ZMod m)ˣ) (htV : ∀ z : ZMod m, (w : ZMod m) * z = 0 → (t : ZMod m) * z = z)
    {κ : ZMod m} (hpκ : (p : ZMod m) * κ = 0) (hwκ : (w : ZMod m) * (1 - κ) = 0)
    (hrel : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 →
      Descent.chi (u * (t : ZMod m)) f = Descent.chi u f) :
    ∀ x, f ((t : ZMod m) * x) = f x := by
  classical
  set H : ZMod m → ℤ := fun x => f ((t : ZMod m) * x) - f x with hH
  have hHchi : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 → Descent.chi u H = 0 := by
    intro u hu
    have hu' : (w : ZMod m) * (u * ((t⁻¹ : (ZMod m)ˣ) : ZMod m)) ≠ 0 := by
      intro h
      apply hu
      calc (w : ZMod m) * u =
          (w : ZMod m) * (u * ((t⁻¹ : (ZMod m)ˣ) : ZMod m)) * (t : ZMod m) := by
            rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one]
        _ = 0 := by rw [h, zero_mul]
    have h1 := hrel _ hu'
    rw [mul_assoc, Units.inv_mul, mul_one] at h1
    rw [hH, CyclicSpectrum.chi_sub, KroneckerDescent.chi_comp_mul, ← h1, sub_self]
  have hper : ∀ z : ZMod m, (p : ZMod m) * z = 0 → ∀ x, H (x + z) = H x := by
    intro z hz x
    have hchi0 : ∀ u, Descent.chi u (fun x => H (x + z) - H x) = 0 := by
      intro u
      rw [CyclicSpectrum.chi_sub, FieldDescent.chi_translate]
      by_cases hu : (w : ZMod m) * u = 0
      · have huz : u * -z = 0 := by
          rw [eq_natCast_mul hm hw hu]
          linear_combination (-(((u.val / p : ℕ) : ZMod m))) * hz
        rw [huz, AddChar.map_zero_eq_one, one_mul, sub_self]
      · rw [hHchi u hu, mul_zero, sub_zero]
    have h := InertiaDescent.eq_zero_of_chi hchi0 x
    linarith
  intro x
  have hxV : (w : ZMod m) * ((1 - κ) * x) = 0 := by rw [← mul_assoc, hwκ, zero_mul]
  have hxU : (p : ZMod m) * (κ * x) = 0 := by rw [← mul_assoc, hpκ, zero_mul]
  have h1 := hper (κ * x) hxU ((1 - κ) * x)
  rw [show (1 - κ) * x + κ * x = x by ring] at h1
  have h2 : H ((1 - κ) * x) = 0 := by simp only [hH, htV _ hxV, sub_self]
  have h3 : H x = 0 := by rw [h1, h2]
  simp only [hH] at h3
  linarith

/-- The count: if `f(t x) = f(x)`, `t` fixes `V` and its powers carry `w` to all of `U ∖ 0`,
then on each coset of `U` the values are `D` (on `V`) and `Z` (elsewhere), so with values in
`{0, ±1}` each point of `V` adds at most `2 (p − 1)` and each other point at most `2` to
`∑ f(x)(f(x) − f(x + z)) = (p − 1) n`: `(p − 1) n ≤ 4 (p − 1) w`. -/
theorem mul_le_of_fixed {f : ZMod m → ℤ} {n : ℕ} {μ : ℤ}
    (hf : ∀ g, ∑ h, f h * f (h + g) = (if g = 0 then (n : ℤ) else 0) + μ)
    (hf1 : ∀ h, f h = -1 ∨ f h = 0 ∨ f h = 1)
    {p w : ℕ} (hm : m = p * w) (hp : 0 < p) (hw : 0 < w)
    (t : ZMod m) (hfix : ∀ x, f (t * x) = f x)
    (htV : ∀ z : ZMod m, (w : ZMod m) * z = 0 → t * z = z)
    {κ : ZMod m} (hpκ : (p : ZMod m) * κ = 0) (hwκ : (w : ZMod m) * (1 - κ) = 0)
    (hU : ∀ z : ZMod m, (p : ZMod m) * z = 0 → z ≠ 0 → ∃ i : ℕ, z = t ^ i * w)
    (hP : (univ.filter fun z : ZMod m => (p : ZMod m) * z = 0).card = p)
    (hV : (univ.filter fun z : ZMod m => (w : ZMod m) * z = 0).card = w) :
    ((p : ℤ) - 1) * n ≤ 4 * ((p : ℤ) - 1) * w := by
  classical
  have hκV : ∀ v : ZMod m, (w : ZMod m) * v = 0 → κ * v = 0 := by
    intro v hv
    rw [eq_natCast_mul hm hw hv]
    linear_combination ((v.val / p : ℕ) : ZMod m) * hpκ
  have htpow : ∀ (i : ℕ) (v : ZMod m), (w : ZMod m) * v = 0 → t ^ i * v = v := by
    intro i v hv
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih => rw [pow_succ, mul_assoc, htV v hv, ih]
  have hfpow : ∀ (i : ℕ) (y : ZMod m), f (t ^ i * y) = f y := by
    intro i y
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih => rw [pow_succ', mul_assoc, hfix, ih]
  have horb : ∀ v z : ZMod m, (w : ZMod m) * v = 0 → (p : ZMod m) * z = 0 → z ≠ 0 →
      f (v + z) = f (v + w) := by
    intro v z hv hz hz0
    obtain ⟨i, hi⟩ := hU z hz hz0
    rw [← hfpow i (v + w), mul_add, htpow i v hv, hi]
  set P := univ.filter fun z : ZMod m => (p : ZMod m) * z = 0 with hPdef
  have hPm : ∀ z, z ∈ P ↔ (p : ZMod m) * z = 0 := fun z => by
    simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and]
  have hP0 : (0 : ZMod m) ∈ P := (hPm 0).2 (mul_zero _)
  have hS : ∀ x : ZMod m, ∑ z ∈ P, f (x + z) =
      f ((1 - κ) * x) + ((p : ℤ) - 1) * f ((1 - κ) * x + w) := by
    intro x
    have hxV : (w : ZMod m) * ((1 - κ) * x) = 0 := by rw [← mul_assoc, hwκ, zero_mul]
    have hxU : (p : ZMod m) * (κ * x) = 0 := by rw [← mul_assoc, hpκ, zero_mul]
    have h1 : ∑ z ∈ P, f (x + z) = ∑ z ∈ P, f ((1 - κ) * x + z) := by
      refine Finset.sum_nbij' (fun z => κ * x + z) (fun z => z - κ * x) ?_ ?_ ?_ ?_ ?_
      · intro z hz
        simp only [hPm] at hz ⊢
        rw [mul_add, hxU, hz, add_zero]
      · intro z hz
        simp only [hPm] at hz ⊢
        rw [mul_sub, hxU, hz, sub_zero]
      · intro z _
        simp
      · intro z _
        simp
      · intro z _
        congr 1
        ring
    rw [h1, ← Finset.add_sum_erase P _ hP0, add_zero]
    have h2 : ∀ z ∈ P.erase 0, f ((1 - κ) * x + z) = f ((1 - κ) * x + w) := by
      intro z hz
      obtain ⟨hz0, hzP⟩ := Finset.mem_erase.1 hz
      exact horb _ z hxV ((hPm z).1 hzP) hz0
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem hP0, hP,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hF1 : ∀ x : ZMod m, (w : ZMod m) * x ≠ 0 → f x = f ((1 - κ) * x + w) := by
    intro x hx
    have hxV : (w : ZMod m) * ((1 - κ) * x) = 0 := by rw [← mul_assoc, hwκ, zero_mul]
    have hxU : (p : ZMod m) * (κ * x) = 0 := by rw [← mul_assoc, hpκ, zero_mul]
    have hκx : κ * x ≠ 0 := by
      intro h0
      apply hx
      calc (w : ZMod m) * x = (w : ZMod m) * ((1 - κ) * x) + (w : ZMod m) * (κ * x) := by ring
        _ = 0 := by rw [hxV, h0, mul_zero, add_zero]
    have := horb ((1 - κ) * x) (κ * x) hxV hxU hκx
    rwa [show (1 - κ) * x + κ * x = x by ring] at this
  have hF0 : ∀ x : ZMod m, (w : ZMod m) * x = 0 → (1 - κ) * x = x := by
    intro x hx
    rw [sub_mul, one_mul, hκV x hx, sub_zero]
  set Tx : ZMod m → ℤ := fun x => ∑ z ∈ P, f x * (f x - f (x + z)) with hTx
  have hTx' : ∀ x, Tx x = (p : ℤ) * (f x * f x) - f x * ∑ z ∈ P, f (x + z) := by
    intro x
    simp only [hTx, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, hP, nsmul_eq_mul,
      Finset.mul_sum]
  have hval : ∀ a b : ℤ, (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
      a * a - a * b ≤ 2 := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num
  have hp' : (0 : ℤ) ≤ (p : ℤ) - 1 := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp
    linarith
  have hbound : ∀ x, Tx x ≤ if (w : ZMod m) * x = 0 then 2 * ((p : ℤ) - 1) else 2 := by
    intro x
    rw [hTx', hS x]
    split_ifs with hx
    · rw [hF0 x hx]
      have h := hval (f x) (f (x + w)) (hf1 _) (hf1 _)
      nlinarith [mul_le_mul_of_nonneg_left h hp']
    · rw [← hF1 x hx]
      have h := hval (f x) (f ((1 - κ) * x)) (hf1 _) (hf1 _)
      nlinarith
  have hsq : ∑ x, f x * f x = n + μ := by
    have h := hf 0
    simpa only [add_zero, ite_true] using h
  have hsumT : ∑ x, Tx x = ((p : ℤ) - 1) * n := by
    have h1 : ∑ x, Tx x = (p : ℤ) * ∑ x, f x * f x - ∑ x, ∑ z ∈ P, f x * f (x + z) := by
      simp only [hTx, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, hP, nsmul_eq_mul,
        Finset.mul_sum]
    rw [h1, hsq, Finset.sum_comm, Finset.sum_congr rfl fun z _ => hf z,
      Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hP0, Finset.sum_const, hP,
      nsmul_eq_mul]
    ring
  have hmZ : (m : ℤ) = p * w := by rw [hm]; push_cast; ring
  have hsumB : ∑ x : ZMod m, (if (w : ZMod m) * x = 0 then 2 * ((p : ℤ) - 1) else 2) =
      4 * ((p : ℤ) - 1) * w := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hV]
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod m)))
      (fun x : ZMod m => (w : ZMod m) * x = 0)
    rw [hV, Finset.card_univ, ZMod.card] at h2
    have h3 : ((univ.filter fun x : ZMod m => ¬ (w : ZMod m) * x = 0).card : ℤ) = m - w := by
      have : (univ.filter fun x : ZMod m => ¬ (w : ZMod m) * x = 0).card = m - w := by omega
      rw [this, Nat.cast_sub (by omega)]
    rw [h3, hmZ]
    ring
  have := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (ZMod m))) => hbound x
  rw [hsumT, hsumB] at this
  exact this

/-- `n = p (A² + B²)` is impossible when `p ∣ n` and `n / p ≡ 3 (mod 4)`. -/
theorem ne_mul_sq_add_sq {n p : ℕ} (hp : 0 < p) (hnp : n % p = 0) (h4 : n / p % 4 = 3)
    (A B : ℤ) : (n : ℤ) ≠ p * (A ^ 2 + B ^ 2) := by
  intro h
  have hq : ((n / p : ℕ) : ℤ) = A ^ 2 + B ^ 2 := by
    have h1 : (n : ℤ) = p * ((n / p : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hnp)]
    have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [h1] at h
    exact mul_left_cancel₀ hp' h
  have h2 : ((A ^ 2 + B ^ 2 : ℤ) : ZMod 4) = 3 := by
    rw [← hq, Int.cast_natCast, ← ZMod.natCast_mod, h4]
    rfl
  have key : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide
  push_cast at h2
  exact key _ _ h2

/-! ### Rows -/

/-- The arithmetic part of the certificate of a row `ZMod m`, `k`, `λ`: `m = p w`, `p` prime,
`gcd(p, w) = 1`, `n = k − λ`, `gcd(p − 1, 2w) = 2`, fewer levels than `p`, `n / p ≡ 3 (mod 4)`;
`t` a unit with `t^(p−1) = 1`, `∑_(l<p−1) t^l = (p − 1)(1 − κ)`, `p κ = w (1 − κ) = 0`,
`t ≡ 1 (mod w)`, `(t − 1) b₀ = w`. -/
def ChannelArith (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ) : Prop :=
  m = p * w ∧ IsPrimeTD p ∧ Nat.Coprime p w ∧ (k : ℤ) - lam = n ∧ (p - 1) % 2 = 0 ∧
    Nat.gcd (p - 1) (2 * w) = 2 ∧ w.divisors.card < p ∧ n % p = 0 ∧ n / p % 4 = 3 ∧
    Nat.Coprime t m ∧ (t : ZMod m) ^ (p - 1) = 1 ∧
    ∑ l ∈ range (p - 1), (t : ZMod m) ^ l = ((p - 1 : ℕ) : ZMod m) * (1 - (κ : ZMod m)) ∧
    (p : ZMod m) * (κ : ZMod m) = 0 ∧ (w : ZMod m) * (1 - (κ : ZMod m)) = 0 ∧
    (p : ZMod m) * ((t : ZMod m) - 1) = 0 ∧ ((t : ZMod m) - 1) * (b0 : ZMod m) = w

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ) :
    Decidable (ChannelArith m k lam n p w t κ b0) := by
  unfold ChannelArith; infer_instance

/-- The certificate of a row: `ChannelArith`; the inertia entries `R` (as in `ConfineCert`);
`t` generates the units mod `p` on `ZMod m / V` and carries `w` around `U ∖ 0`; `|U| = p`,
`|V| = w`; the level counts `L`; the sign classes `Vs` (`4 u_V = w u_V = 0`); the sign check
(the levels off `Vs` cannot flip) and the subset check. All finite, for `decide +kernel`. -/
def ChannelCert (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ)
    (R L : List (ℕ × ℕ × ℕ)) (Vs : List ℕ) : Prop :=
  ChannelArith m k lam n p w t κ b0 ∧
    (∀ r ∈ range (n + 1), IsPrimeTD r → n % r = 0 → ∃ x ∈ R, x.1 = r ∧ ∀ g ∈ w.divisors,
      m / g % r ^ x.2.1 = 0 ∧
        t % m % (m / g) % (m / g / r ^ x.2.1) = r ^ x.2.2 % (m / g / r ^ x.2.1)) ∧
    (∀ x : ZMod m, (w : ZMod m) * x ≠ 0 → ∃ i ∈ range (p - 1),
      (w : ZMod m) * x = (w : ZMod m) * (t : ZMod m) ^ i) ∧
    (∀ z : ZMod m, (p : ZMod m) * z = 0 → z ≠ 0 → ∃ i ∈ range (p - 1),
      z = (t : ZMod m) ^ i * w) ∧
    (univ.filter fun z : ZMod m => (p : ZMod m) * z = 0).card = p ∧
    (univ.filter fun z : ZMod m => (w : ZMod m) * z = 0).card = w ∧
    (∀ g ∈ w.divisors,
      (Confinement.lcOf L g).1 =
        (univ.filter fun u : ZMod m => ¬ p ∣ u.val ∧ Nat.gcd u.val w = g).card ∧
      (Confinement.lcOf L g).2 =
        (univ.filter fun u : ZMod m => p ∣ u.val ∧ Nat.gcd u.val w = g).card) ∧
    (∀ uV ∈ Vs, uV < m ∧ (4 : ZMod m) * (uV : ZMod m) = 0 ∧ (w : ZMod m) * (uV : ZMod m) = 0) ∧
    (∀ N ∈ w.divisors.powerset, (∀ uV ∈ Vs, Nat.gcd uV w ∉ N) →
      ((w : ℕ) : ℤ) ∣ n * ∑ g ∈ w.divisors,
        (if g ∈ N then -((Confinement.lcOf L g).2 : ℤ) else ((Confinement.lcOf L g).2 : ℤ)) →
        N = ∅) ∧
    (∀ S ∈ w.divisors.powerset, 1 ∈ S →
      ((w : ℕ) : ℤ) ∣ n * ∑ g ∈ w.divisors,
        (if g ∈ S then ((Confinement.lcOf L g).1 : ℤ) else -((Confinement.lcOf L g).2 : ℤ)) →
        S = w.divisors)

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ) (R L : List (ℕ × ℕ × ℕ))
    (Vs : List ℕ) : Decidable (ChannelCert m k lam n p w t κ b0 R L Vs) := by
  unfold ChannelCert; infer_instance

/-- A row the rule kills: a certificate and `4 w < n`. -/
def ChannelRow (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ)
    (R L : List (ℕ × ℕ × ℕ)) (Vs : List ℕ) : Prop :=
  ChannelCert m k lam n p w t κ b0 R L Vs ∧ 4 * w < n

instance (m : ℕ) [NeZero m] (k : ℕ) (lam : ℤ) (n p w t κ b0 : ℕ) (R L : List (ℕ × ℕ × ℕ))
    (Vs : List ℕ) : Decidable (ChannelRow m k lam n p w t κ b0 R L Vs) := by
  unfold ChannelRow; infer_instance

/-- A row meeting `ChannelRow` has no SDS on `ZMod m`: the levels (`exists_level_sign`), the sign
classes (`sign_pos`), uniformity (`dvd_of_levels` and the checks) and B2 with the count
(`fixed_of_rel`, `mul_le_of_fixed`) give `n ≤ 4 w`, against the last check. -/
theorem not_hasSDS_of_channelRow {m : ℕ} [NeZero m] {k : ℕ} {lam : ℤ} {n p w t κ b0 : ℕ}
    {R L : List (ℕ × ℕ × ℕ)} {Vs : List ℕ} (h : ChannelRow m k lam n p w t κ b0 R L Vs) :
    ¬ HasSDS (ZMod m) k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨⟨⟨hm, hpT, hpw, hn, hpe, hgcd, hdiv, hnp, hn4, htm, htr, hS, hpκ, hwκ, hpt, hb0⟩,
    hR, hgen, hU, hP, hV, hLC, hVs, hsign, hsub⟩, hbound⟩ := h
  have hp := hpT.prime
  have hp1 := hp.one_lt
  have hp0 := hp.pos
  have hw0 : w ≠ 0 := fun h0 => NeZero.ne m (by rw [hm, h0, mul_zero])
  have hw : 0 < w := Nat.pos_of_ne_zero hw0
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
    rintro rfl
    simp at hn4
  set tu : (ZMod m)ˣ := ZMod.unitOfCoprime t htm with htudef
  have htu : (tu : ZMod m) = t := ZMod.coe_unitOfCoprime t htm
  have htV : ∀ z : ZMod m, (w : ZMod m) * z = 0 → (tu : ZMod m) * z = z := by
    intro z hz
    rw [htu, eq_natCast_mul hm hw hz]
    linear_combination ((z.val / p : ℕ) : ZMod m) * hpt
  have htrans : ∀ y : ZMod m, (p : ZMod m) * y = 0 →
      ((tu : ZMod m) - 1) * (((y.val / w : ℕ) : ZMod m) * (b0 : ZMod m)) = y := by
    intro y hy
    have hm' : m = w * p := by rw [hm, mul_comm]
    conv_rhs => rw [eq_natCast_mul hm' hp0 hy]
    rw [htu]
    linear_combination ((y.val / w : ℕ) : ZMod m) * hb0
  have hlev : ∀ g, ∃ (σ : ℤ) (y : ZMod m), g ∈ w.divisors → (σ = 1 ∨ σ = -1) ∧
      (p : ZMod m) * y = 0 ∧ ∀ u : ZMod m, ¬ p ∣ u.val → Nat.gcd u.val w = g →
        Descent.chi (u * (tu : ZMod m)) f = σ * ZMod.stdAddChar (u * y) * Descent.chi u f := by
    intro g
    by_cases hg : g ∈ w.divisors
    · obtain ⟨σ, y, hσ, hy, hrel⟩ := exists_level_sign hn0 hf hp hm hpw (Nat.even_iff.2 hpe)
        hgcd tu (by rw [htu]; exact htr) (by rw [htu]; exact hS) hpκ hwκ
        (Nat.dvd_of_mem_divisors hg) fun r hr hrn => by
          obtain ⟨x, -, -, hx⟩ := hR r (Finset.mem_range.2 (Nat.lt_succ_of_le
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hrn))) (isPrimeTD_of_prime hr)
            (Nat.mod_eq_zero_of_dvd hrn)
          obtain ⟨h1, h2⟩ := hx g hg
          refine ⟨x.2.1, x.2.2, Nat.dvd_of_mod_eq_zero h1, ?_⟩
          rw [htu, ZMod.val_natCast]
          exact h2
      exact ⟨σ, y, fun _ => ⟨hσ, hy, hrel⟩⟩
    · exact ⟨1, 0, fun h0 => absurd h0 hg⟩
  choose σ Y hY using hlev
  -- the sign classes
  have hforced : ∀ uV ∈ Vs, σ (Nat.gcd uV w) = 1 := by
    intro uV huV
    obtain ⟨hlt, h4, hwV⟩ := hVs uV huV
    have hg : Nat.gcd uV w ∈ w.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
    obtain ⟨hσ, hy, hrel⟩ := hY _ hg
    rcases hσ with h1 | h1
    · exact h1
    · exfalso
      have hb := htrans _ hy
      have hval : ((uV : ZMod m)).val = uV := ZMod.val_natCast_of_lt hlt
      obtain ⟨A, B, hAB⟩ := sign_pos
        (f := fun x => f (x + (((Y (Nat.gcd uV w)).val / w : ℕ) : ZMod m) * (b0 : ZMod m)))
        (autocorr_translate hf _) hm hp1 hw hpw tu htV
        (fun x hx => by
          obtain ⟨i, -, hi⟩ := hgen x hx
          exact ⟨i, by rw [htu]; exact hi⟩) hP hV h4 hwV
        (fun u hu hpu => by
          have hpu' : ¬ p ∣ u.val := fun h =>
            hu ((InertiaDescent.natCast_mul_eq_zero_iff hm hw u).2 h)
          have hgu : Nat.gcd u.val w = Nat.gcd uV w := by rw [gcd_val_eq_of hm hp0 hpu, hval]
          rw [chi_translate_rel (hrel u hpu' hgu) hb, h1]
          push_cast
          ring)
      exact ne_mul_sq_add_sq hp0 hnp hn4 A B hAB
  -- uniformity
  have hYd : ∀ g ∈ w.divisors, (p : ZMod m) * Y g = 0 ∧ ∀ u : ZMod m, ¬ p ∣ u.val →
      Nat.gcd u.val w = g →
        Descent.chi (u * (tu : ZMod m)) f = σ g * ZMod.stdAddChar (u * Y g) * Descent.chi u f :=
    fun g hg => ⟨(hY g hg).2.1, (hY g hg).2.2⟩
  have hdvd : ∀ x : ZMod m, (p : ZMod m) * x = 0 → ((w : ℕ) : ℤ) ∣ n * ∑ g ∈ w.divisors,
      σ g * (if Y g = x then ((Confinement.lcOf L g).1 : ℤ)
        else -((Confinement.lcOf L g).2 : ℤ)) := fun x hx =>
    dvd_of_levels hf hp1 hm hpw (tu : ZMod m) σ Y hYd (fun g => (Confinement.lcOf L g).1)
      (fun g => (Confinement.lcOf L g).2) (fun g hg => (hLC g hg).1) (fun g hg => (hLC g hg).2)
      hx
  obtain ⟨x0, hx0P, hx0⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := w.divisors.image Y) (t := univ.filter fun z : ZMod m => (p : ZMod m) * z = 0)
    (by rw [hP]; exact lt_of_le_of_lt Finset.card_image_le hdiv)
  have hx0p : (p : ZMod m) * x0 = 0 := (Finset.mem_filter.1 hx0P).2
  have hYx0 : ∀ g ∈ w.divisors, Y g ≠ x0 := fun g hg h0 =>
    hx0 (Finset.mem_image.2 ⟨g, hg, h0⟩)
  have hσ1 : ∀ g ∈ w.divisors, σ g = 1 := by
    set N := w.divisors.filter fun g => σ g = -1 with hN
    have hNmem : N ∈ w.divisors.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    have hNf : ∀ uV ∈ Vs, Nat.gcd uV w ∉ N := by
      intro uV huV hmem
      have := (Finset.mem_filter.1 hmem).2
      rw [hforced uV huV] at this
      norm_num at this
    have hd := hdvd x0 hx0p
    have hsum : ∑ g ∈ w.divisors, σ g * (if Y g = x0 then ((Confinement.lcOf L g).1 : ℤ)
        else -((Confinement.lcOf L g).2 : ℤ)) =
        -∑ g ∈ w.divisors, (if g ∈ N then -((Confinement.lcOf L g).2 : ℤ)
          else ((Confinement.lcOf L g).2 : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [ite_eq_right (hYx0 g hg)]
      rcases (hY g hg).1 with h1 | h1
      · have : g ∉ N := by simp [hN, h1]
        rw [ite_eq_right this, h1]
        ring
      · have : g ∈ N := by simp [hN, hg, h1]
        rw [ite_eq_left this, h1]
        ring
    rw [hsum, mul_neg, dvd_neg] at hd
    have hN0 := hsign N hNmem hNf hd
    intro g hg
    rcases (hY g hg).1 with h1 | h1
    · exact h1
    · have : g ∈ N := by simp [hN, hg, h1]
      rw [hN0] at this
      simp at this
  have hw1 : 1 ∈ w.divisors := Nat.one_mem_divisors.2 hw0
  have hYall : ∀ g ∈ w.divisors, Y g = Y 1 := by
    set S := w.divisors.filter fun g => Y g = Y 1 with hS'
    have hd := hdvd (Y 1) (hY 1 hw1).2.1
    have hsum : ∑ g ∈ w.divisors, σ g * (if Y g = Y 1 then ((Confinement.lcOf L g).1 : ℤ)
        else -((Confinement.lcOf L g).2 : ℤ)) =
        ∑ g ∈ w.divisors, (if g ∈ S then ((Confinement.lcOf L g).1 : ℤ)
          else -((Confinement.lcOf L g).2 : ℤ)) := by
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [hσ1 g hg, one_mul]
      simp only [hS', Finset.mem_filter, hg, true_and]
    rw [hsum] at hd
    have hSeq := hsub S (Finset.mem_powerset.2 (Finset.filter_subset _ _))
      (Finset.mem_filter.2 ⟨hw1, rfl⟩) hd
    intro g hg
    have : g ∈ S := hSeq ▸ hg
    exact (Finset.mem_filter.1 this).2
  -- B2: a translate is fixed by `t`; the count
  have hb := htrans (Y 1) (hY 1 hw1).2.1
  set b := (((Y 1).val / w : ℕ) : ZMod m) * (b0 : ZMod m) with hbdef
  have hrel' : ∀ u : ZMod m, (w : ZMod m) * u ≠ 0 →
      Descent.chi (u * (tu : ZMod m)) (fun x => f (x + b)) =
        Descent.chi u (fun x => f (x + b)) := by
    intro u hu
    have hpu : ¬ p ∣ u.val := fun h => hu ((InertiaDescent.natCast_mul_eq_zero_iff hm hw u).2 h)
    have hg : Nat.gcd u.val w ∈ w.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hw0⟩
    have h1 := (hY _ hg).2.2 u hpu rfl
    rw [hσ1 _ hg, hYall _ hg] at h1
    rw [chi_translate_rel h1 hb]
    push_cast
    ring
  have hfix := fixed_of_rel hm hw tu htV hpκ hwκ hrel'
  have key := mul_le_of_fixed (f := fun x => f (x + b)) (autocorr_translate hf b)
    (fun h => hf1 _) hm hp0 hw (tu : ZMod m) hfix htV hpκ hwκ
    (fun z hz hz0 => by
      obtain ⟨i, -, hi⟩ := hU z hz hz0
      exact ⟨i, by rw [htu]; exact hi⟩) hP hV
  have h1 : (1 : ℤ) < p := by exact_mod_cast hp1
  have h2 : (4 * w : ℤ) < n := by exact_mod_cast hbound
  nlinarith

end IntegerChannel

end SignedDifferenceSets
