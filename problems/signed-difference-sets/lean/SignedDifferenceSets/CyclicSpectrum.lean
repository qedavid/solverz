module

public import SignedDifferenceSets.KroneckerDescent

/-!
# Primitive parts of the coset sums on a cyclic group (A3, H118)

For `f : ZMod v → ℤ` and `d ∣ v`, `per d f x = ∑_{w < v/d} f (x + d w)` is the coset sum of `f` over
`x + dℤ_v`, with `χ_u(per d f) = (v/d) χ_u(f)` when `d u = 0`, else `0` (`chi_per`). The primitive
parts `prim f d = d · per d f − ∑_{e ∣ d, e < d} prim f e` (`primV` on the values `per e f x`) split
`d · per d f = ∑_{e ∣ d} prim f e` (`sum_primV`) and carry exactly the characters of order `d`:
`χ_u(prim f d) = v χ_u(f)` if `addOrderOf u = d`, else `0` (`chi_prim`).

On `ZMod d` itself, Kronecker descent (`KroneckerDescent.exists_chi_mul_eq`) turns into
`prim g d (t e) = ε prim g d (e + j)` (`prim_descent`) for `g` with autocorrelation
`n [x = 0] + μ` and `t` in the decomposition group of the primes over `n`. For an SDS on `ZMod v`
the coset sums `lev D d` on `ZMod d` are such a `g` (`IsSDS.lev_autocorr`), and their coset sums
on `ZMod e`, `e ∣ d`, are `lev D e` (`per_lev`), so `prim (lev D d) e` is computed from the lower
levels alone (`prim_lev`).
-/

@[expose] public section

open ComplexConjugate

namespace SignedDifferenceSets

namespace CyclicSpectrum

/-! ### Primitive parts of values indexed by divisors -/

/-- `primV pv d = d · pv d − ∑_{e ∣ d, e < d} primV pv e`. -/
def primV (pv : ℕ → ℤ) (d : ℕ) : ℤ :=
  d * pv d - ∑ e ∈ d.properDivisors.attach, primV pv e.1
termination_by d
decreasing_by exact (Nat.mem_properDivisors.1 e.2).2

theorem primV_eq (pv : ℕ → ℤ) (d : ℕ) :
    primV pv d = d * pv d - ∑ e ∈ d.properDivisors, primV pv e := by
  rw [primV, Finset.sum_attach d.properDivisors (fun e => primV pv e)]

theorem sum_primV (pv : ℕ → ℤ) {d : ℕ} (hd : d ≠ 0) :
    ∑ e ∈ d.divisors, primV pv e = d * pv d := by
  rw [← Nat.insert_self_properDivisors hd, Finset.sum_insert Nat.self_notMem_properDivisors,
    primV_eq]
  ring

theorem primV_congr {pv pv' : ℕ → ℤ} {d : ℕ} (hd : d ≠ 0)
    (h : ∀ e ∈ d.divisors, pv e = pv' e) : primV pv d = primV pv' d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rw [primV_eq, primV_eq, h d (Nat.mem_divisors_self d hd)]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hed, hlt⟩ := Nat.mem_properDivisors.1 he
  have he0 : e ≠ 0 := by rintro rfl; exact hd (zero_dvd_iff.1 hed)
  exact ih e hlt he0 fun x hx =>
    h x (Nat.mem_divisors.2 ⟨(Nat.mem_divisors.1 hx).1.trans hed, hd⟩)

variable {v : ℕ} [NeZero v]

/-! ### Characters on `ZMod v` -/

theorem chi_sub (u : ZMod v) (f g : ZMod v → ℤ) :
    Descent.chi u (fun x => f x - g x) = Descent.chi u f - Descent.chi u g := by
  simp only [Descent.chi, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem chi_const_mul (u : ZMod v) (c : ℤ) (f : ZMod v → ℤ) :
    Descent.chi u (fun x => c * f x) = c * Descent.chi u f := by
  simp only [Descent.chi, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem chi_sum {ι : Type*} (s : Finset ι) (u : ZMod v) (f : ι → ZMod v → ℤ) :
    Descent.chi u (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, Descent.chi u (f i) := by
  simp only [Descent.chi, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Fourier uniqueness on `ZMod v`. -/
theorem eq_of_chi_eq {f g : ZMod v → ℤ} (h : ∀ u, Descent.chi u f = Descent.chi u g) : f = g := by
  funext x
  have h1 := KroneckerDescent.sum_chi_mul_stdAddChar f x
  have h2 := KroneckerDescent.sum_chi_mul_stdAddChar g x
  simp only [h] at h1
  rw [h1] at h2
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne v)
  exact_mod_cast mul_left_cancel₀ hv h2

/-! ### Coset sums and primitive parts on `ZMod v` -/

/-- The coset sum of `f` over `x + d ℤ_v`. -/
def per (d : ℕ) (f : ZMod v → ℤ) (x : ZMod v) : ℤ :=
  ∑ w ∈ Finset.range (v / d), f (x + ((d * w : ℕ) : ZMod v))

theorem per_self (f : ZMod v → ℤ) (x : ZMod v) : per v f x = f x := by
  simp [per, Nat.div_self (NeZero.pos v)]

theorem chi_per {d : ℕ} (hd : d ∣ v) (f : ZMod v → ℤ) (u : ZMod v) :
    Descent.chi u (per d f) =
      if (d : ZMod v) * u = 0 then ((v / d : ℕ) : ℂ) * Descent.chi u f else 0 := by
  have h1 : Descent.chi u (per d f) = ∑ w ∈ Finset.range (v / d),
      ZMod.stdAddChar (u * -((d * w : ℕ) : ZMod v)) * Descent.chi u f := by
    unfold per
    rw [chi_sum]
    exact Finset.sum_congr rfl fun w _ => FieldDescent.chi_translate u _ f
  set ζ : ℂ := ZMod.stdAddChar (-((d : ZMod v) * u)) with hζ
  have h2 : ∀ w : ℕ, (ZMod.stdAddChar (u * -((d * w : ℕ) : ZMod v)) : ℂ) = ζ ^ w := by
    intro w
    rw [hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  rw [h1]
  simp only [h2, ← Finset.sum_mul]
  have hζm : ζ ^ (v / d) = 1 := by
    rw [hζ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    have hv : ((v / d : ℕ) : ZMod v) * (d : ZMod v) = 0 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hd, ZMod.natCast_self]
    have : ((v / d : ℕ) : ZMod v) * -((d : ZMod v) * u) = 0 := by
      linear_combination (-u) * hv
    rw [this, AddChar.map_zero_eq_one]
  split_ifs with hdu
  · have : ζ = 1 := by rw [hζ, hdu, neg_zero, AddChar.map_zero_eq_one]
    simp [this]
  · have hζ1 : ζ ≠ 1 := by
      rw [hζ, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := v)), Ne,
        ZMod.injective_stdAddChar.eq_iff, neg_eq_zero]
      exact hdu
    rw [geom_sum_eq hζ1, hζm, sub_self, zero_div, zero_mul]

/-- The primitive part of `f` at `d`. -/
def prim (f : ZMod v → ℤ) (d : ℕ) (x : ZMod v) : ℤ := primV (fun e => per e f x) d

omit [NeZero v] in
theorem prim_eq (f : ZMod v → ℤ) (d : ℕ) (x : ZMod v) :
    prim f d x = d * per d f x - ∑ e ∈ d.properDivisors, prim f e x :=
  primV_eq _ d

/-- `prim f d` carries exactly the characters of order `d`. -/
theorem chi_prim (f : ZMod v → ℤ) (d : ℕ) (hd : d ∣ v) (u : ZMod v) :
    Descent.chi u (prim f d) = if addOrderOf u = d then (v : ℂ) * Descent.chi u f else 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  have hd0 : d ≠ 0 := fun h => by subst h; exact NeZero.ne v (zero_dvd_iff.1 hd)
  have hfun : prim f d = fun x => (d : ℤ) * per d f x - ∑ e ∈ d.properDivisors, prim f e x :=
    funext fun x => prim_eq f d x
  rw [hfun, chi_sub, chi_const_mul, chi_sum, chi_per hd,
    Finset.sum_congr rfl fun e he => ih e (Nat.mem_properDivisors.1 he).2
      ((Nat.mem_properDivisors.1 he).1.trans hd), Finset.sum_ite_eq, Int.cast_natCast]
  have hdu : (d : ZMod v) * u = 0 ↔ addOrderOf u ∣ d := by
    rw [← nsmul_eq_mul, addOrderOf_dvd_iff_nsmul_eq_zero]
  have hvd : (d : ℂ) * ((v / d : ℕ) : ℂ) = v := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
  by_cases h1 : addOrderOf u = d
  · rw [ite_eq_left (hdu.2 (h1 ▸ dvd_rfl)),
      ite_eq_right (by rw [h1]; exact Nat.self_notMem_properDivisors),
      ite_eq_left h1, ← mul_assoc, hvd, sub_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : addOrderOf u ∣ d
    · have h3 : addOrderOf u ∈ d.properDivisors := Nat.mem_properDivisors.2
        ⟨h2, lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h2) h1⟩
      rw [ite_eq_left (hdu.2 h2), ite_eq_left h3, ← mul_assoc, hvd, sub_self]
    · rw [ite_eq_right (mt hdu.1 h2),
        ite_eq_right (fun h3 => h2 (Nat.mem_properDivisors.1 h3).1), mul_zero, sub_zero]

omit [NeZero v] in
/-- `d · per d f = ∑_{e ∣ d} prim f e`. -/
theorem sum_prim (f : ZMod v → ℤ) {d : ℕ} (hd : d ≠ 0) (x : ZMod v) :
    ∑ e ∈ d.divisors, prim f e x = d * per d f x :=
  sum_primV (fun e => per e f x) hd

/-! ### Units of `ZMod d` are the elements of order `d` -/

theorem addOrderOf_eq_iff_isUnit {d : ℕ} [NeZero d] (hd : 1 < d) (w : ZMod d) :
    addOrderOf w = d ↔ IsUnit w := by
  obtain ⟨a, -, rfl⟩ : ∃ a, a < d ∧ w = (a : ZMod d) :=
    ⟨w.val, w.val_lt, (ZMod.natCast_zmod_val w).symm⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.2 hd.ne'
    simp only [Nat.cast_zero, addOrderOf_zero, not_isUnit_zero, iff_false]
    omega
  · rw [ZMod.addOrderOf_coe' _ ha.ne', ZMod.isUnit_iff_coprime, Nat.coprime_comm, Nat.Coprime]
    constructor
    · intro h
      rcases Nat.div_eq_self.1 h with h0 | h1
      · omega
      · exact h1
    · intro h
      rw [h, Nat.div_one]

/-! ### Kronecker descent on the primitive part -/

/-- Kronecker descent on `ZMod d`: for `g` with autocorrelation `n [x = 0] + μ` and `t` in the
decomposition group of the primes over `n`, `prim g d (t e) = ε prim g d (e + j)`. -/
theorem prim_descent {d : ℕ} [NeZero d] (hd1 : 1 < d) {g : ZMod d → ℤ} {n : ℕ} {μ : ℤ}
    (hn : n ≠ 0) (hg : ∀ x, ∑ h, g h * g (h + x) = (if x = 0 then (n : ℤ) else 0) + μ)
    (t : (ZMod d)ˣ)
    (hq : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ a e : ℕ, q ^ a ∣ d ∧ (t : ZMod d).val ≡ q ^ e [MOD d / q ^ a]) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ j : ZMod d,
      ∀ e, prim g d ((t : ZMod d) * e) = ε * prim g d (e + j) := by
  obtain ⟨ε, j, hε, hchi⟩ := KroneckerDescent.exists_chi_mul_eq hd1 hn hg t hq
  obtain ⟨εz, hεz, rfl⟩ : ∃ εz : ℤ, (εz = 1 ∨ εz = -1) ∧ (εz : ℂ) = ε := by
    rcases hε with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  have hε2 : (εz : ℂ) * εz = 1 := by rcases hεz with rfl | rfl <;> norm_num
  set ti : ZMod d := ((t⁻¹ : (ZMod d)ˣ) : ZMod d) with hti
  refine ⟨εz, hεz, ti * (j : ZMod d), fun e => ?_⟩
  have key := congrFun (eq_of_chi_eq (f := fun e => prim g d ((t : ZMod d) * e))
    (g := fun e => εz * prim g d (e + ti * (j : ZMod d))) fun w => ?_) e
  · exact key
  rw [KroneckerDescent.chi_comp_mul, chi_const_mul, FieldDescent.chi_translate,
    chi_prim g d dvd_rfl, chi_prim g d dvd_rfl]
  by_cases hw : IsUnit w
  · obtain ⟨wu, rfl⟩ := hw
    have hord : addOrderOf (wu : ZMod d) = d := (addOrderOf_eq_iff_isUnit hd1 _).2 wu.isUnit
    have hord' : addOrderOf ((wu : ZMod d) * ti) = d :=
      (addOrderOf_eq_iff_isUnit hd1 _).2 (wu * t⁻¹).isUnit
    rw [ite_eq_left hord', ite_eq_left hord]
    have h1 := hchi (wu * t⁻¹)
    simp only [Units.val_mul] at h1
    rw [mul_assoc, Units.inv_mul, mul_one, ← hti] at h1
    rw [h1]
    have hψ : (ZMod.stdAddChar ((wu : ZMod d) * -(ti * (j : ZMod d))) : ℂ) *
        ZMod.stdAddChar ((wu : ZMod d) * ti * (j : ZMod d)) = 1 := by
      rw [← AddChar.map_add_eq_mul, show (wu : ZMod d) * -(ti * (j : ZMod d)) +
        (wu : ZMod d) * ti * (j : ZMod d) = 0 by ring, AddChar.map_zero_eq_one]
    linear_combination (-(d : ℂ) * Descent.chi ((wu : ZMod d) * ti) g) *
      ((εz : ℂ) * εz * hψ + hε2)
  · have h1 : addOrderOf w ≠ d := fun h => hw ((addOrderOf_eq_iff_isUnit hd1 w).1 h)
    have h2 : addOrderOf (w * ti) ≠ d := fun h => hw (by
      have hu := ((addOrderOf_eq_iff_isUnit hd1 _).1 h).mul t.isUnit
      rwa [mul_assoc, hti, Units.inv_mul, mul_one] at hu)
    rw [ite_eq_right h1, ite_eq_right h2]
    ring

/-! ### Coset sums along `ZMod m → ZMod d` -/

section Csum

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [DecidableEq H]

/-- Coset sums of an integer function along `φ`. -/
def csum (φ : G →+ H) (F : G → ℤ) (h : H) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x => φ x = h), F x

theorem csum_comp {K : Type*} [AddCommGroup K] [Fintype H] [DecidableEq K] (φ : G →+ H)
    (ψ : H →+ K) (F : G → ℤ) (k : K) :
    csum ψ (csum φ F) k = csum (ψ.comp φ) F k := by
  unfold csum
  simp only [Finset.sum_filter]
  have hh : ∀ h : H, (if ψ h = k then ∑ x, if φ x = h then F x else 0 else 0) =
      ∑ x, if φ x = h then (if ψ (φ x) = k then F x else 0) else 0 := by
    intro h
    split_ifs with hh
    · refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · symm
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with h1 h2 <;> simp_all
  rw [Finset.sum_congr rfl fun h _ => hh h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

end Csum

/-- `ZMod m → ZMod d` for `d ∣ m`, as an additive map. -/
def castMap {m d : ℕ} (hd : d ∣ m) : ZMod m →+ ZMod d :=
  (ZMod.castHom hd (ZMod d)).toAddMonoidHom

theorem castMap_apply {m d : ℕ} (hd : d ∣ m) (x : ZMod m) : castMap hd x = ZMod.cast x := rfl

theorem castMap_surjective {m d : ℕ} (hd : d ∣ m) : Function.Surjective (castMap hd) :=
  ZMod.ringHom_surjective (ZMod.castHom hd (ZMod d))

theorem castMap_comp {m d e : ℕ} (hd : d ∣ m) (he : e ∣ d) :
    (castMap he).comp (castMap hd) = castMap (he.trans hd) := by
  ext x
  simp only [AddMonoidHom.comp_apply, castMap]
  exact congrArg (fun φ : ZMod m →+* ZMod e => φ x) (ZMod.castHom_comp he hd)

/-- `per d F x` is the coset sum of `F` along `ZMod m → ZMod d` at the image of `x`. -/
theorem per_eq_csum {m d : ℕ} [NeZero m] [NeZero d] (hd : d ∣ m) (F : ZMod m → ℤ)
    (x : ZMod m) : per d F x = csum (castMap hd) F (castMap hd x) := by
  classical
  unfold per csum
  have hlt : ∀ y, y < m / d → d * y < m := fun y hy => by
    calc d * y < d * (m / d) := Nat.mul_lt_mul_of_pos_left hy (NeZero.pos d)
      _ = m := Nat.mul_div_cancel' hd
  have hinj : Set.InjOn (fun w : ℕ => x + ((d * w : ℕ) : ZMod m)) (Finset.range (m / d)) := by
    intro w hw w' hw' h
    simp only [Finset.coe_range, Set.mem_Iio] at hw hw'
    have h' : ((d * w : ℕ) : ZMod m) = ((d * w' : ℕ) : ZMod m) := add_left_cancel h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt w hw),
      Nat.mod_eq_of_lt (hlt w' hw')] at h'
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos d) h'
  rw [← Finset.sum_image hinj]
  congr 1
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add]
    have : castMap hd ((d * w : ℕ) : ZMod m) = 0 := by
      rw [castMap_apply, ZMod.cast_natCast hd, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [this, add_zero]
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have h := card_fibre_eq (castMap_surjective hd) (c := m / d)
      (by rw [ZMod.card, ZMod.card, Nat.div_mul_cancel hd]) (castMap hd x)
    exact h.le

/-! ### The levels of an SDS on `ZMod v` -/

/-- The coset sums of `D` on `ZMod d`. -/
def lev (D : ZMod v → SignType) {d : ℕ} (hd : d ∣ v) : ZMod d → ℤ :=
  csum (castMap hd) (fun x => (D x : ℤ))

/-- The coset sums of `lev D d` on `ZMod e`, `e ∣ d`, are `lev D e`. -/
theorem per_lev (D : ZMod v → SignType) {d e : ℕ} [NeZero d] [NeZero e] (hd : d ∣ v)
    (he : e ∣ d) (x : ZMod d) : per e (lev D hd) x = lev D (he.trans hd) (castMap he x) := by
  rw [per_eq_csum he, lev, csum_comp, castMap_comp, lev]

/-- The primitive parts of `lev D d` come from the lower levels: `prim (lev D d) e x` is `primV`
of the values `lev D e' (x mod e')`. -/
theorem prim_lev (D : ZMod v → SignType) {d e : ℕ} [NeZero d] (hd : d ∣ v) (he : e ∣ d)
    (x : ZMod d) (pv : ℕ → ℤ)
    (hpv : ∀ e' (he' : e' ∣ d), pv e' = lev D (he'.trans hd) (castMap he' x)) :
    prim (lev D hd) e x = primV pv e := by
  have he0 : e ≠ 0 := by rintro rfl; exact NeZero.ne d (zero_dvd_iff.1 he)
  refine primV_congr he0 fun e' he' => ?_
  have he'd : e' ∣ d := (Nat.mem_divisors.1 he').1.trans he
  have : NeZero e' := ⟨by rintro rfl; exact he0 (zero_dvd_iff.1 (Nat.mem_divisors.1 he').1)⟩
  rw [per_lev D hd he'd, hpv e' he'd]

omit [NeZero v] in
/-- Coset sums commute with translation. -/
theorem per_translate (d : ℕ) (f : ZMod v → ℤ) (b x : ZMod v) :
    per d (fun y => f (y + b)) x = per d f (x + b) := by
  unfold per
  exact Finset.sum_congr rfl fun w _ => by rw [add_right_comm]

omit [NeZero v] in
/-- Primitive parts commute with translation. -/
theorem prim_translate (f : ZMod v → ℤ) (d : ℕ) (b x : ZMod v) :
    prim (fun y => f (y + b)) d x = prim f d (x + b) := by
  unfold prim
  congr 1
  funext e
  exact per_translate e f b x

/-- The levels of a translate of `D` are translates of its levels. -/
theorem lev_translate (D : ZMod v → SignType) {d : ℕ} (hd : d ∣ v) (b : ZMod v) (x : ZMod d) :
    lev (fun y => D (y + b)) hd x = lev D hd (x + castMap hd b) := by
  unfold lev csum
  simp only [Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun y => ?_
  simp only [Equiv.coe_addRight, map_add, add_left_inj]

/-- `d · lev D d = ∑_{e ∣ d} prim (lev D d) e`. -/
theorem sum_prim_lev (D : ZMod v → SignType) {d : ℕ} [NeZero d] (hd : d ∣ v) (x : ZMod d) :
    ∑ e ∈ d.divisors, prim (lev D hd) e x = d * lev D hd x := by
  rw [sum_prim _ (NeZero.ne d), per_self]

/-- The autocorrelation of `lev D d` for an SDS: `n [x = 0] + λ v/d` (C3). -/
theorem IsSDS.lev_autocorr {k : ℕ} {lam : ℤ} {D : ZMod v → SignType} (hD : IsSDS k lam D)
    (hn : 0 ≤ (k : ℤ) - lam) {d : ℕ} [NeZero d] (hd : d ∣ v) (x : ZMod d) :
    ∑ h, lev D hd h * lev D hd (h + x) =
      (if x = 0 then ((((k : ℤ) - lam).toNat : ℕ) : ℤ) else 0) + lam * ((v / d : ℕ) : ℤ) := by
  have hcard : Fintype.card (ZMod v) = v / d * Fintype.card (ZMod d) := by
    rw [ZMod.card, ZMod.card, Nat.div_mul_cancel hd]
  have hφ := castMap_surjective (m := v) hd
  have hnZ : (((k : ℤ) - lam).toNat : ℤ) = (k : ℤ) - lam := Int.toNat_of_nonneg hn
  rw [hnZ]
  by_cases hx : x = 0
  · subst hx
    simp only [add_zero, ite_true]
    rw [show lev D hd = contract (castMap hd) D from rfl, hD.contract_sq (castMap hd),
      card_fibre_eq hφ hcard, Nat.cast_sub (one_le_of_card hcard), Nat.cast_one]
    ring
  · rw [show lev D hd = contract (castMap hd) D from rfl, hD.contract_autocorr (castMap hd) x hx,
      card_fibre_eq hφ hcard, ite_eq_right hx, zero_add]

end CyclicSpectrum

end SignedDifferenceSets
