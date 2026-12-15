module

public import SignedDifferenceSets.MultiplierPartialG
public import SignedDifferenceSets.ComplementSearch
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The ramified multiplier divisibility (RM-div, R89)

`a : G → ℤ` with autocorrelation `n·[g = 0] + μ`, `|G| = q v'`, `q` prime, `q ∤ v'`,
`n = q^E n'` with `q ∤ n'`, and `t` prime to `|G|` with `t ≡ q^f (mod v')`: `t` lies in the
decomposition group of `q`. Then `q^(E−1) ∣ W(g)` for `W = a^(t) a^(−1) − μ G`
(`pow_dvd_cross_ram`); `gcd(q, v) = 1` is not needed.

Characters take values in `𝔸 = 𝕎 k [X] / Φ_q`, `k = GaloisField q φ(v')`. `π = ζ − 1` is a
uniformizer in the weak sense of `PiAdic` (`A/π ≅ k` a domain, `π` regular, `⋂ πʳ 𝔸 = 0`), so
`𝔸` is a domain and every nonzero element is `πʳ` times a non-multiple of `π`. The ring map
`σ` (Frobenius`^f` on `𝕎 k`, `ζ ↦ ζ^t`) has `π ∣ σ π`, so it never lowers the `π`-order;
from `x y = n = σ x σ y` the orders of `x` and `σ x` agree and `n ∣ σ(x) y`
(`PiAdic.dvd_map_mul`). Since `q ~ π^(q−1)` (`associated_pow_q`), Fourier inversion gives
`n ∣ |G| W(g)` in `𝔸`, hence `q^E ∣ q v' W(g)` in `ℤ`. Credit: Miller, arXiv:2511.10231,
Thm 7 (difference-set form); the SDS form: R89.
-/

@[expose] public section

open AddMonoidAlgebra Polynomial

namespace SignedDifferenceSets

namespace RM

/-! ### Weak uniformizers -/

section PiAdic

variable {A : Type*} [CommRing A]

/-- `π` acts as a uniformizer: `π ∣ x y` gives `π ∣ x` or `π ∣ y`, `π ∤ 1`, `π` is regular
and no nonzero element is divisible by every power of `π`. -/
structure PiAdic (π : A) : Prop where
  prime : ∀ x y : A, π ∣ x * y → π ∣ x ∨ π ∣ y
  not_dvd_one : ¬ π ∣ 1
  reg : ∀ x : A, π * x = 0 → x = 0
  sep : ∀ x : A, x ≠ 0 → ∃ r : ℕ, ¬ π ^ r ∣ x

namespace PiAdic

variable {π : A} (h : PiAdic π)
include h

theorem pow_reg (r : ℕ) {x : A} (hx : π ^ r * x = 0) : x = 0 := by
  induction r generalizing x with
  | zero => simpa using hx
  | succ r ih => exact h.reg x (ih (by rw [← mul_assoc, ← pow_succ]; exact hx))

theorem pow_cancel (r : ℕ) {x y : A} (hxy : π ^ r * x = π ^ r * y) : x = y :=
  sub_eq_zero.1 (h.pow_reg r (by rw [mul_sub, hxy, sub_self]))

theorem le_of_pow_dvd {r s : ℕ} {x : A} (hx : ¬ π ∣ x) (hd : π ^ r ∣ π ^ s * x) : r ≤ s := by
  by_contra hrs
  obtain ⟨c, hc⟩ := hd
  refine hx ⟨π ^ (r - s - 1) * c, h.pow_cancel s (hc.trans ?_)⟩
  rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add, show s + 1 + (r - s - 1) = r by omega]

theorem exists_split {x : A} (hx : x ≠ 0) : ∃ r y, x = π ^ r * y ∧ ¬ π ∣ y := by
  classical
  have hex : ∃ r, ¬ π ^ (r + 1) ∣ x := by
    obtain ⟨r, hr⟩ := h.sep x hx
    exact ⟨r, fun hd => hr (dvd_trans (pow_dvd_pow π r.le_succ) hd)⟩
  have hr : π ^ Nat.find hex ∣ x := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd x
    · have := not_not.1 (Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega))
      rwa [Nat.sub_add_cancel hpos] at this
  obtain ⟨y, hy⟩ := hr
  refine ⟨Nat.find hex, y, hy, fun hd => Nat.find_spec hex ?_⟩
  obtain ⟨c, hc⟩ := hd
  exact ⟨c, hy.trans (by rw [hc, pow_succ, mul_assoc])⟩

theorem mul_ne_zero' {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  obtain ⟨a, x1, rfl, hx1⟩ := h.exists_split hx
  obtain ⟨b, y1, rfl, hy1⟩ := h.exists_split hy
  intro h0
  have h1 : x1 * y1 = 0 := h.pow_reg (a + b) (by rw [pow_add]; linear_combination h0)
  rcases h.prime x1 y1 (by rw [h1]; exact dvd_zero π) with h2 | h2
  exacts [hx1 h2, hy1 h2]

theorem isDomain [Nontrivial A] : IsDomain A :=
  @NoZeroDivisors.to_isDomain A _ _ ⟨fun {x y} hxy => by
    by_contra hc
    rw [not_or] at hc
    exact h.mul_ne_zero' hc.1 hc.2 hxy⟩

/-- The key step: from `x y = n = σ x σ y` with `n = π^N w`, `w` a unit, and `π ∣ σ π`,
`n ∣ σ(x) y`. -/
theorem dvd_map_mul (σ : A →+* A) (hσ : π ∣ σ π) {n x y w : A} {N : ℕ} (hw : IsUnit w)
    (hn : n = π ^ N * w) (hxy : x * y = n) (hσxy : σ x * σ y = n) : n ∣ σ x * y := by
  have hw1 : ¬ π ∣ w := fun hd => h.not_dvd_one (dvd_trans hd (isUnit_iff_dvd_one.1 hw))
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hn
    exact hw1 (by rw [h.pow_reg N hn.symm]; exact dvd_zero π)
  have hx : x ≠ 0 := by rintro rfl; rw [zero_mul] at hxy; exact hn0 hxy.symm
  have hy : y ≠ 0 := by rintro rfl; rw [mul_zero] at hxy; exact hn0 hxy.symm
  have hsx : σ x ≠ 0 := by intro h0; rw [h0, zero_mul] at hσxy; exact hn0 hσxy.symm
  have hsy : σ y ≠ 0 := by intro h0; rw [h0, mul_zero] at hσxy; exact hn0 hσxy.symm
  obtain ⟨a, x1, hxa, hx1⟩ := h.exists_split hx
  obtain ⟨b, y1, hyb, hy1⟩ := h.exists_split hy
  obtain ⟨c, x2, hxc, hx2⟩ := h.exists_split hsx
  obtain ⟨d, y2, hyd, hy2⟩ := h.exists_split hsy
  have hmap (r : ℕ) {z : A} (hz : π ^ r ∣ z) : π ^ r ∣ σ z := by
    obtain ⟨e, rfl⟩ := hz
    rw [map_mul, map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hσ r) _
  have hac : a ≤ c := h.le_of_pow_dvd hx2 (by
    rw [← hxc]; exact hmap a (by rw [hxa]; exact dvd_mul_right _ _))
  have hbd : b ≤ d := h.le_of_pow_dvd hy2 (by
    rw [← hyd]; exact hmap b (by rw [hyb]; exact dvd_mul_right _ _))
  have hval (r s : ℕ) (u1 u2 : A) (hu1 : ¬ π ∣ u1) (hu2 : ¬ π ∣ u2)
      (he : π ^ r * u1 = π ^ s * u2) : r = s :=
    le_antisymm (h.le_of_pow_dvd hu2 ⟨u1, he.symm⟩) (h.le_of_pow_dvd hu1 ⟨u2, he⟩)
  have hnot (u1 u2 : A) (h1 : ¬ π ∣ u1) (h2 : ¬ π ∣ u2) : ¬ π ∣ u1 * u2 := fun hd =>
    (h.prime u1 u2 hd).elim h1 h2
  have e1 : a + b = N := hval _ _ _ _ (hnot _ _ hx1 hy1) hw1 (by
    rw [pow_add, ← hn, ← hxy, hxa, hyb]; ring)
  have e2 : c + d = N := hval _ _ _ _ (hnot _ _ hx2 hy2) hw1 (by
    rw [pow_add, ← hn, ← hσxy, hxc, hyd]; ring)
  have hca : c = a := by omega
  refine ⟨(hw.unit⁻¹ : Aˣ) * (x2 * y1), ?_⟩
  have hwu : w * ((hw.unit⁻¹ : Aˣ) : A) = 1 := hw.mul_val_inv
  rw [hxc, hyb, hn, hca, ← e1, pow_add]
  linear_combination (-(π ^ a * π ^ b * x2 * y1)) * hwu

end PiAdic

end PiAdic

/-! ### The ring `𝔸 = 𝕎 k [X] / Φ_q` -/

section Ring

variable (q : ℕ) [hq : Fact q.Prime] (k : Type*) [Field k] [CharP k q]

/-- `𝕎 k [X] / Φ_q`. -/
abbrev Cyc : Type _ := AdjoinRoot (cyclotomic q (WittVector q k))

/-- The root `ζ` of `Φ_q`. -/
noncomputable abbrev zeta : Cyc q k := AdjoinRoot.root _

variable {q k}

omit [CharP k q] in
theorem monic_cyc : (cyclotomic q (WittVector q k)).Monic := cyclotomic.monic q _

/-- `𝔸 → k`, `ζ ↦ 1`. -/
noncomputable def ev : Cyc q k →+* k :=
  AdjoinRoot.lift WittVector.constantCoeff 1 (by
    rw [eval₂_eq_eval_map, map_cyclotomic, eval_one_cyclotomic_prime, CharP.cast_eq_zero])

theorem ev_zeta : ev (zeta q k) = 1 := AdjoinRoot.lift_root _

theorem ev_of (r : WittVector q k) : ev (AdjoinRoot.of _ r) = r.coeff 0 := AdjoinRoot.lift_of _

omit [CharP k q] in
theorem sum_zeta_pow : ∑ i ∈ Finset.range q, zeta q k ^ i = 0 := by
  have e := congrArg (fun p => p.eval₂ (AdjoinRoot.of (cyclotomic q (WittVector q k))) (zeta q k))
    (cyclotomic_prime (WittVector q k) q)
  simpa [eval₂_finsetSum] using e.symm.trans (AdjoinRoot.eval₂_root _)

omit [CharP k q] in
theorem zeta_pow_q : zeta q k ^ q = 1 := by
  have h := geom_sum_mul (zeta q k) q
  rw [sum_zeta_pow, zero_mul] at h
  exact (sub_eq_zero.1 h.symm)

omit [CharP k q] in
/-- `ζ − 1 ∣ q`. -/
theorem sub_one_dvd_q : zeta q k - 1 ∣ (q : Cyc q k) := by
  have key : (q : Cyc q k) = ∑ i ∈ Finset.range q, (1 - zeta q k ^ i) := by
    rw [Finset.sum_sub_distrib, sum_zeta_pow, sub_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  rw [key]
  refine Finset.dvd_sum fun i _ => ?_
  have h : zeta q k - 1 ∣ zeta q k ^ i - 1 := by simpa using sub_dvd_pow_sub_pow (zeta q k) 1 i
  rwa [← dvd_neg, neg_sub] at h

omit [CharP k q] in
/-- `q ∣ (ζ − 1)^q`. -/
theorem q_dvd_pow : (q : Cyc q k) ∣ (zeta q k - 1) ^ q := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hq.out (zeta q k) (-1)
  rw [← sub_eq_add_neg, zeta_pow_q] at hr
  rw [hr]
  have h1 : (q : Cyc q k) ∣ 1 + (-1) ^ q := by
    rcases hq.out.eq_two_or_odd' with h2 | hodd
    · have hc : ((q : ℕ) : Cyc q k) = 2 := by
        have := congrArg (Nat.cast (R := Cyc q k)) h2
        rwa [Nat.cast_ofNat] at this
      refine ⟨1, ?_⟩
      rw [hc, Even.neg_one_pow ⟨1, by omega⟩]
      norm_num
    · rw [Odd.neg_one_pow hodd, add_neg_cancel]
      exact dvd_zero _
  refine dvd_add h1 ⟨zeta q k * (-1) * r, by ring⟩

theorem ev_sub_one : ev (zeta q k - 1) = 0 := by rw [map_sub, ev_zeta, map_one, sub_self]

/-- `p ∣ r` in `𝕎 k` when the constant coefficient vanishes. -/
theorem witt_dvd_of_coeff_zero [PerfectRing k q] {r : WittVector q k} (hr : r.coeff 0 = 0) :
    (q : WittVector q k) ∣ r := by
  rcases eq_or_ne r 0 with rfl | h0
  · exact dvd_zero _
  obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul r h0
  rcases m with _ | m
  · rw [pow_zero, one_mul] at hr
    exact absurd hr hb
  · exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero m)) _

/-- No nonzero element of `𝕎 k` is divisible by every power of `p`. -/
theorem witt_eq_zero_of_forall [PerfectRing k q] {r : WittVector q k}
    (h : ∀ m : ℕ, (q : WittVector q k) ^ m ∣ r) :
    r = 0 := by
  by_contra h0
  obtain ⟨m, b, hb, hr⟩ := WittVector.exists_eq_pow_p_mul r h0
  obtain ⟨c, hc⟩ := h (m + 1)
  rw [hr, pow_succ, mul_assoc] at hc
  have e1 := mul_left_cancel₀ (pow_ne_zero m (WittVector.p_nonzero q k)) hc
  have e := congrArg WittVector.constantCoeff e1
  rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at e
  exact hb e

/-- `ev x = 0` gives `ζ − 1 ∣ x`. -/
theorem dvd_of_ev_eq_zero [PerfectRing k q] {x : Cyc q k} (hx : ev x = 0) : zeta q k - 1 ∣ x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨h1, hh⟩ : X - C 1 ∣ p - C (p.eval 1) := X_sub_C_dvd_sub_C_eval
  have hmk := congrArg (AdjoinRoot.mk (cyclotomic q (WittVector q k))) hh
  rw [map_sub, map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, map_one]
    at hmk
  have hx' : ev (AdjoinRoot.of _ (p.eval 1)) = 0 := by
    rw [← hx, sub_eq_iff_eq_add.1 hmk, map_add, map_mul, ev_sub_one, zero_mul, zero_add]
  rw [ev_of] at hx'
  obtain ⟨c, hc⟩ := witt_dvd_of_coeff_zero hx'
  rw [sub_eq_iff_eq_add.1 hmk, hc, map_mul, map_natCast]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left sub_one_dvd_q _)

/-- `q x = 0` gives `x = 0`: `𝔸` is free over the domain `𝕎 k` of characteristic `0`. -/
theorem eq_zero_of_q_mul {x : Cyc q k} (hx : (q : Cyc q k) * x = 0) : x = 0 := by
  let pb := AdjoinRoot.powerBasis' (monic_cyc (q := q) (k := k))
  apply pb.basis.repr.injective
  refine Finsupp.ext fun i => ?_
  have h2 : (q : WittVector q k) • x = 0 := by rw [Algebra.smul_def, map_natCast]; exact hx
  have := congrArg (fun z => pb.basis.repr z i) h2
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at this
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 this).resolve_left (WittVector.p_nonzero q k)

omit [CharP k q] in
/-- `q^m ∣ x` gives `p^m ∣` every coordinate of `x`. -/
theorem coord_dvd {x : Cyc q k} {m : ℕ} (h : (q : Cyc q k) ^ m ∣ x)
    (i : Fin (AdjoinRoot.powerBasis' (monic_cyc (q := q) (k := k))).dim) :
    (q : WittVector q k) ^ m ∣
      (AdjoinRoot.powerBasis' (monic_cyc (q := q) (k := k))).basis.repr x i := by
  obtain ⟨y, rfl⟩ := h
  have e : (q : Cyc q k) ^ m * y = ((q : WittVector q k) ^ m) • y := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

theorem piAdic [PerfectRing k q] : PiAdic (zeta q k - 1) where
  prime x y hd := by
    have : ev x * ev y = 0 := by
      obtain ⟨c, hc⟩ := hd
      rw [← map_mul, hc, map_mul, ev_sub_one, zero_mul]
    rcases mul_eq_zero.1 this with h | h
    exacts [Or.inl (dvd_of_ev_eq_zero h), Or.inr (dvd_of_ev_eq_zero h)]
  not_dvd_one hd := by
    obtain ⟨c, hc⟩ := hd
    have := congrArg ev hc
    rw [map_one, map_mul, ev_sub_one, zero_mul] at this
    exact one_ne_zero this
  reg x hx := by
    obtain ⟨c, hc⟩ := sub_one_dvd_q (q := q) (k := k)
    exact eq_zero_of_q_mul (by rw [hc, mul_comm _ c, mul_assoc, hx, mul_zero])
  sep x hx := by
    by_contra hall
    push Not at hall
    apply hx
    let pb := AdjoinRoot.powerBasis' (monic_cyc (q := q) (k := k))
    apply pb.basis.repr.injective
    refine Finsupp.ext fun i => ?_
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    refine witt_eq_zero_of_forall fun m => coord_dvd ?_ i
    refine dvd_trans ?_ (hall (q * m))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd q_dvd_pow m

theorem nontrivial : Nontrivial (Cyc q k) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg ev h
    rw [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩

theorem isDomain [PerfectRing k q] : IsDomain (Cyc q k) :=
  have := nontrivial (q := q) (k := k)
  piAdic.isDomain

theorem zeta_ne_one [PerfectRing k q] : zeta q k ≠ 1 := by
  intro h
  have := nontrivial (q := q) (k := k)
  have h0 := piAdic.reg (π := zeta q k - 1) 1 (by rw [h, sub_self, zero_mul])
  exact one_ne_zero h0

theorem isPrimitiveRoot_zeta [PerfectRing k q] : IsPrimitiveRoot (zeta q k) q :=
  IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime zeta_pow_q zeta_ne_one)

/-- `(ζ − 1)^(q − 1)` and `q` are associated. -/
theorem associated_pow_q [PerfectRing k q] :
    Associated ((zeta q k - 1) ^ (q - 1)) (q : Cyc q k) := by
  have := isDomain (q := q) (k := k)
  have hζ := isPrimitiveRoot_zeta (q := q) (k := k)
  rw [← eval_one_cyclotomic_prime (R := Cyc q k) (p := q),
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [← Nat.totient_prime hq.out, ← hζ.card_primitiveRoots, ← Finset.prod_const]
  refine Associated.prod _ _ _ fun η hη => ?_
  have : NeZero q := ⟨hq.out.ne_zero⟩
  obtain ⟨i, -, hi, rfl⟩ := hζ.isPrimitiveRoot_iff.mp (isPrimitiveRoot_of_mem_primitiveRoots hη)
  simpa using (hζ.associated_sub_one_pow_sub_one_of_coprime hi).neg_right

end Ring

/-! ### RM-div: `q^(E−1) ∣ W(g)` -/

section Divisibility

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

open _root_.SignedDifferenceSets.Witt in
/-- RM-div at one prime `q ∥ |G|`: `n = q^E n'`, `q ∤ n'`, `t ≡ q^f (mod v')` with
`|G| = q v'`: `q^(E−1) ∣ W(g)` for `W = a^(t) a^(−1) − μ`. -/
theorem pow_dvd_cross_ram {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) {q E f t v' : ℕ}
    (hq : q.Prime) {n' : ℤ} (hn : n = (q : ℤ) ^ E * n') (hn' : ¬ (q : ℤ) ∣ n')
    (hv : Fintype.card G = q * v') (hqv : ¬ q ∣ v') (htv : Nat.Coprime t (Fintype.card G))
    (htf : t % v' = q ^ f % v') (σ : G ≃+ G) (hσ : ∀ x, σ x = t • x) (g : G) :
    (q : ℤ) ^ (E - 1) ∣ ∑ h, a (σ.symm (h + g)) * a h - μ := by
  have : Fact q.Prime := ⟨hq⟩
  have hv0 : 0 < v' := Nat.pos_of_ne_zero fun h0 => by
    have := Fintype.card_pos (α := G)
    rw [hv, h0, mul_zero] at this
    omega
  have hcop : Nat.Coprime q v' := (Nat.Prime.coprime_iff_not_dvd hq).2 hqv
  have hF : Nat.totient v' ≠ 0 := (Nat.totient_pos.2 hv0).ne'
  have hdvd : v' ∣ Nat.card (GaloisField q (Nat.totient v')) - 1 := by
    rw [GaloisField.card q _ hF]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).1 (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨ξ, hξ⟩ := Witt.exists_isPrimitiveRoot_of_dvd hdvd
  have : NeZero v' := ⟨hv0.ne'⟩
  have := isDomain (q := q) (k := GaloisField q (Nat.totient v'))
  have hζ := isPrimitiveRoot_zeta (q := q) (k := GaloisField q (Nat.totient v'))
  have hinj : Function.Injective
      (AdjoinRoot.of (cyclotomic q (WittVector q (GaloisField q (Nat.totient v'))))) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [degree_cyclotomic, Nat.totient_prime hq]
      exact_mod_cast (show q - 1 ≠ 0 by have := hq.two_le; omega))
  have hτW : IsPrimitiveRoot (WittVector.teichmuller q ξ) v' :=
    hξ.map_of_injective teichmuller_injective
  obtain ⟨τ, hτdef⟩ : ∃ τ : Cyc q (GaloisField q (Nat.totient v')),
      τ = AdjoinRoot.of _ (WittVector.teichmuller q ξ) := ⟨_, rfl⟩
  have hτ : IsPrimitiveRoot τ v' := hτdef ▸ hτW.map_of_injective hinj
  have hρ : IsPrimitiveRoot (zeta q (GaloisField q (Nat.totient v')) * τ) (Fintype.card G) := by
    rw [IsPrimitiveRoot.iff_orderOf, (Commute.all _ τ).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hζ.eq_orderOf, ← hτ.eq_orderOf]; exact hcop), ← hζ.eq_orderOf,
      ← hτ.eq_orderOf, hv]
  have : NeZero (Fintype.card G) := ⟨Fintype.card_ne_zero⟩
  have : HasEnoughRootsOfUnity (Cyc q (GaloisField q (Nat.totient v'))) (Fintype.card G) :=
    ⟨⟨_, hρ⟩, rootsOfUnity.isCyclic _ _⟩
  have : HasEnoughRootsOfUnity (Cyc q (GaloisField q (Nat.totient v')))
      (Monoid.exponent (Multiplicative G)) :=
    HasEnoughRootsOfUnity.of_dvd _
      (by simpa using Group.exponent_dvd_card (G := Multiplicative G))
  have : Fintype (Multiplicative G →* (Cyc q (GaloisField q (Nat.totient v')))ˣ) :=
    Fintype.ofFinite _
  -- the ring map `σA`: Frobenius`^f` on `𝕎 k`, `ζ ↦ ζ^t`
  have htq : Nat.Coprime t q := Nat.Coprime.coprime_dvd_right ⟨v', hv⟩ htv
  let F : WittVector q (GaloisField q (Nat.totient v')) →+*
      WittVector q (GaloisField q (Nat.totient v')) :=
    (WittVector.frobenius : WittVector q (GaloisField q (Nat.totient v')) →+* _) ^ f
  let σA : Cyc q (GaloisField q (Nat.totient v')) →+* Cyc q (GaloisField q (Nat.totient v')) :=
    AdjoinRoot.lift ((AdjoinRoot.of _).comp F) (zeta q _ ^ t) (by
      rw [eval₂_eq_eval_map, map_cyclotomic]
      exact ((hζ.pow_of_coprime t htq).isRoot_cyclotomic hq.pos).eq_zero)
  have hσof (r : WittVector q (GaloisField q (Nat.totient v'))) :
      σA (AdjoinRoot.of _ r) = AdjoinRoot.of _ (F r) := AdjoinRoot.lift_of _
  have hσζ : σA (zeta q _) = zeta q _ ^ t := AdjoinRoot.lift_root _
  have hσρ : σA (zeta q _ * τ) = (zeta q _ * τ) ^ t := by
    rw [map_mul, hσζ, mul_pow, hτdef, hσof, frobenius_pow_apply hξ hτW.pow_eq_one f, map_pow,
      ← hτdef, ← pow_mod_orderOf τ (q ^ f), ← pow_mod_orderOf τ t, ← hτ.eq_orderOf, htf]
  have hσchi (χ : Multiplicative G →* (Cyc q (GaloisField q (Nat.totient v')))ˣ) (x : G) :
      σA (chiVal χ x) = chiVal χ (t • x) := by
    obtain ⟨i, -, hi⟩ := hρ.eq_pow_of_pow_eq_one (chiVal_pow_card χ x)
    rw [chiVal_nsmul, ← hi, map_pow, hσρ, ← pow_mul, ← pow_mul, mul_comm t i]
  have hσπ : zeta q (GaloisField q (Nat.totient v')) - 1 ∣ σA (zeta q _ - 1) := by
    rw [map_sub, map_one, hσζ]
    simpa using sub_dvd_pow_sub_pow (zeta q (GaloisField q (Nat.totient v'))) 1 t
  -- `n = π^((q−1)E) w`, `w` a unit
  obtain ⟨u, hu⟩ := associated_pow_q (q := q) (k := GaloisField q (Nat.totient v'))
  have hn'u : IsUnit ((n' : ℤ) : Cyc q (GaloisField q (Nat.totient v'))) := by
    have h1 : IsUnit ((n' : ℤ) : WittVector q (GaloisField q (Nat.totient v'))) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ (by
        have e : WittVector.constantCoeff ((n' : ℤ) : WittVector q (GaloisField q
            (Nat.totient v'))) = (n' : GaloisField q (Nat.totient v')) := map_intCast _ _
        change WittVector.constantCoeff ((n' : ℤ) : WittVector q (GaloisField q
            (Nat.totient v'))) ≠ 0
        rw [e]
        exact fun h0 => hn' ((CharP.intCast_eq_zero_iff _ q n').1 h0))
    simpa using h1.map (AdjoinRoot.of (cyclotomic q (WittVector q
      (GaloisField q (Nat.totient v')))))
  have hnw : ((n : ℤ) : Cyc q (GaloisField q (Nat.totient v'))) =
      (zeta q _ - 1) ^ ((q - 1) * E) *
        ((u : Cyc q (GaloisField q (Nat.totient v'))) ^ E * (n' : Cyc q _)) := by
    rw [hn, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hu, pow_mul]
    ring
  have hw : IsUnit ((u : Cyc q (GaloisField q (Nat.totient v'))) ^ E * (n' : Cyc q _)) :=
    (u.isUnit.pow E).mul hn'u
  -- every character value of `W` is divisible by `n`
  have hchar (χ : Multiplicative G →* (Cyc q (GaloisField q (Nat.totient v')))ˣ) :
      ((n : ℤ) : Cyc q (GaloisField q (Nat.totient v'))) ∣
        ∑ y, ((∑ h, a (σ.symm (h + y)) * a h - μ : ℤ) : Cyc q _) * chiVal χ y := by
    have e1 := congrArg (chiAlg χ)
      (ofFun_cross (R := Cyc q (GaloisField q (Nat.totient v'))) (fun x => a (σ.symm x)) a μ)
    have e2 := congrArg (chiAlg χ)
      (ofFun_mul_ofFun_neg_of_autocorr (R := Cyc q (GaloisField q (Nat.totient v'))) ha)
    simp only [map_sub, map_mul, map_intCast, chiAlg_ofFun, chiAlg_univSum] at e1
    simp only [map_mul, map_add, map_intCast, chiAlg_ofFun, chiAlg_univSum] at e2
    have hterm (y : G) :
        ((a (σ.symm y) : ℤ) : Cyc q (GaloisField q (Nat.totient v'))) * chiVal χ y =
          σA (((a (σ.symm y) : ℤ) : Cyc q _) * chiVal χ (σ.symm y)) := by
      rw [map_mul, map_intCast, hσchi, ← hσ, AddEquiv.apply_symm_apply]
    have hfrob : ∑ x, ((a (σ.symm x) : ℤ) : Cyc q (GaloisField q (Nat.totient v'))) *
        chiVal χ x = σA (∑ x, ((a x : ℤ) : Cyc q _) * chiVal χ x) := by
      rw [map_sum]
      exact Fintype.sum_equiv σ.symm.toEquiv _ _ hterm
    rw [hfrob] at e1
    rw [e1]
    by_cases hχ : χ = 1
    · subst hχ
      have hfix : σA (∑ x, ((a x : ℤ) : Cyc q (GaloisField q (Nat.totient v'))) * chiVal 1 x) =
          ∑ x, ((a x : ℤ) : Cyc q _) * chiVal 1 x := by
        simp only [chiVal_one, mul_one]
        rw [← Int.cast_sum, map_intCast]
      rw [hfix, e2, add_sub_cancel_right]
    · rw [sum_chiVal_eq_zero hχ, mul_zero, sub_zero]
      rw [sum_chiVal_eq_zero hχ, mul_zero, add_zero] at e2
      refine piAdic.dvd_map_mul σA hσπ hw hnw e2 ?_
      rw [← map_mul, e2, map_intCast]
  -- Fourier inversion: `n ∣ |G| W(g)` in `𝔸`, then in `ℤ`
  have hinv := sum_dual_inversion (R := Cyc q (GaloisField q (Nat.totient v')))
    (fun y => ((∑ h, a (σ.symm (h + y)) * a h - μ : ℤ) : Cyc q _)) g
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (Fintype.card G : ℤ) * (∑ h, a (σ.symm (h + g)) * a h - μ) :=
    ⟨_, rfl⟩
  have hdiv : ((n : ℤ) : Cyc q (GaloisField q (Nat.totient v'))) ∣ ((z : ℤ) : Cyc q _) := by
    rw [hz, Int.cast_mul, Int.cast_natCast, ← hinv]
    exact Finset.dvd_sum fun χ _ => (hchar χ).mul_right _
  have hqE : (q : Cyc q (GaloisField q (Nat.totient v'))) ^ E ∣ ((z : ℤ) : Cyc q _) :=
    dvd_trans ⟨(n' : Cyc q _), by rw [hn]; push_cast; ring⟩ hdiv
  have hdim : 0 < (AdjoinRoot.powerBasis'
      (monic_cyc (q := q) (k := GaloisField q (Nat.totient v')))).dim := by
    change 0 < (cyclotomic q (WittVector q (GaloisField q (Nat.totient v')))).natDegree
    rw [natDegree_cyclotomic, Nat.totient_prime hq]
    have := hq.two_le
    omega
  have hrep : (AdjoinRoot.powerBasis' (monic_cyc (q := q)
      (k := GaloisField q (Nat.totient v')))).basis.repr ((z : ℤ) : Cyc q _) ⟨0, hdim⟩ =
        (z : WittVector q (GaloisField q (Nat.totient v'))) := by
    have e : ((z : ℤ) : Cyc q (GaloisField q (Nat.totient v'))) =
        (z : WittVector q (GaloisField q (Nat.totient v'))) •
          (AdjoinRoot.powerBasis' (monic_cyc (q := q)
            (k := GaloisField q (Nat.totient v')))).basis ⟨0, hdim⟩ := by
      rw [PowerBasis.basis_eq_pow, Fin.val_mk, pow_zero, Algebra.smul_def, mul_one, map_intCast]
    rw [e, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have hW := coord_dvd hqE ⟨0, hdim⟩
  rw [hrep] at hW
  have hZ := prime_pow_dvd_of_dvd_intCast hW
  rw [hz, hv, Nat.cast_mul, mul_assoc] at hZ
  rcases E with _ | E
  · simp
  · rw [pow_succ'] at hZ
    rw [Nat.add_sub_cancel]
    have h2 := (mul_dvd_mul_iff_left (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)).1 hZ
    exact ((Nat.isCoprime_iff_coprime.2 hcop).pow_left).dvd_of_dvd_mul_left h2

end Divisibility

/-! ### RM: `n₁ ∣ W` and `n₁ > μ'` make `t` a multiplier, fixing a translate -/

section Multiplier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `x ↦ t x` for `t` prime to `|G|`. -/
noncomputable def smulEquiv (G : Type*) [AddCommGroup G] [Fintype G] {t : ℕ}
    (ht : Nat.Coprime t (Fintype.card G)) : G ≃+ G :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun x : G => t • x) (smul_add t))
    (Finite.injective_iff_bijective.1 (show Function.Injective fun x : G => t • x by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 ht)))

omit [DecidableEq G] in
theorem smulEquiv_apply {t : ℕ} (ht : Nat.Coprime t (Fintype.card G)) (x : G) :
    smulEquiv G ht x = t • x := rfl

/-- With `L = 0` every `u ≥ 0` with `Σ u = m`, `Σ u² = m²` is a point mass. -/
theorem pointMass_zero {m : ℤ} (hm : 0 < m) : MF.PointMass G m 0 := fun u hac hsum hge =>
  MF.exists_eq_ite_of_nonneg (fun y => by simpa using hge y) hsum
    (by simpa using hac 0) hm

/-- MF's tail with the divisibility `n₁ ∣ W` as a hypothesis (copied from
`MF.exists_multiplier_of_partial`): `t` is a multiplier, `a x = a (t x − g)`. -/
theorem exists_multiplier_of_dvd {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0)
    {n₁ m : ℤ} (hnm : n = n₁ * m) (hn₁ : 0 < n₁)
    {c : ℕ} (hb : ∀ x, |a x| ≤ c) {s : ℤ} (hs : ∑ x, a x = s) {L : ℤ}
    (hL : (c : ℤ) * c * Fintype.card G - 2 * c * s + μ < n₁ * (L + 1))
    (hpt : MF.PointMass G m L) {t : ℕ} (σ : G ≃+ G) (hσ : ∀ x, σ x = t • x)
    (hnw0 : ∀ g, n₁ ∣ ∑ h, a (σ.symm (h + g)) * a h - μ) :
    ∃ g : G, ∀ x, a x = a (t • x - g) := by
  have ha' := autocorr_comp ha σ.symm
  obtain ⟨w, hw⟩ : ∃ w : G → ℤ, w = fun g => ∑ h, a (σ.symm (h + g)) * a h - μ := ⟨_, rfl⟩
  have hnw' (g : G) : ∃ c, w g = n₁ * c := by rw [hw]; exact hnw0 g
  choose u hu using hnw'
  have hs2 := sum_sq_of_autocorr ha
  rw [hs] at hs2
  have e2 := ofFun_mul_ofFun_neg_of_autocorr (R := ℤ) ha
  have e1 := ofFun_mul_ofFun_neg_of_autocorr (R := ℤ) ha'
  have e6 := ofFun_intCast_mul_univSum (R := ℤ) a hs
  have e4 := ofFun_intCast_mul_univSum (R := ℤ) (s := s) (fun x => a (-x))
    (by rw [← hs]; exact Fintype.sum_equiv (Equiv.neg G) _ _ fun _ => rfl)
  have e3 := ofFun_intCast_mul_univSum (R := ℤ) (s := s) (fun x => a (σ.symm x))
    (by rw [← hs]; exact Fintype.sum_equiv σ.symm.toEquiv _ _ fun _ => rfl)
  have e5 := ofFun_intCast_mul_univSum (R := ℤ) (s := s) (fun x => a (σ.symm (-x)))
    (by rw [← hs]; exact Fintype.sum_equiv ((Equiv.neg G).trans σ.symm.toEquiv) _ _ fun _ => rfl)
  have e7 := ofFun_intCast_mul_univSum (R := ℤ) (fun _ : G => (1 : ℤ))
    (s := (Fintype.card G : ℤ)) (by simp)
  have e8 : (s : ℤ[G]) ^ 2 = (n : ℤ[G]) + (μ : ℤ[G]) * ((Fintype.card G : ℤ) : ℤ[G]) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℤ[G]) hs2
  have hW := ofFun_cross (R := ℤ) (fun x => a (σ.symm x)) a μ
  have hV := ofFun_cross (R := ℤ) a (fun x => a (σ.symm x)) μ
  simp only [Int.cast_id] at e1 e2 e3 e4 e5 e6 e7 hW hV
  rw [← hw] at hW
  have hwneg : (fun g => ∑ h, a (h + g) * a (σ.symm h) - μ) = fun g => w (-g) := by
    funext g
    rw [hw]
    simp only [sub_left_inj]
    exact Fintype.sum_equiv (Equiv.addRight g) _ _ (fun h => by simp [mul_comm])
  rw [hwneg] at hV
  have e7' : univSum ℤ G * univSum ℤ G =
      ((Fintype.card G : ℤ) : ℤ[G]) * univSum ℤ G := e7
  have hww : ofFun w * ofFun (fun g => w (-g)) = (n : ℤ[G]) ^ 2 := by
    rw [hW, hV]
    linear_combination
      (ofFun a * ofFun fun x => a (-x)) * e1 + ((n : ℤ[G]) + (μ : ℤ[G]) * univSum ℤ G) * e2 -
      (μ : ℤ[G]) * (ofFun fun x => a (-x)) * e3 - (μ : ℤ[G]) * (s : ℤ[G]) * e4 -
      (μ : ℤ[G]) * (ofFun fun x => a (σ.symm (-x))) * e6 - (μ : ℤ[G]) * (s : ℤ[G]) * e5 +
      2 * (μ : ℤ[G]) ^ 2 * e7' - 2 * (μ : ℤ[G]) * univSum ℤ G * e8
  have hwT : ofFun w * univSum ℤ G = (n : ℤ[G]) * univSum ℤ G := by
    rw [hW]
    linear_combination (ofFun fun x => a (σ.symm x)) * e4 + (s : ℤ[G]) * e3 -
      (μ : ℤ[G]) * e7' + univSum ℤ G * e8
  have hwac (g : G) : ∑ y, w y * w (y + g) = if g = 0 then n ^ 2 else 0 := by
    have h := hww
    rw [ofFun_mul_ofFun_neg, ← Int.cast_pow, intCast_eq_ofFun] at h
    have := congrFun (ofFun_injective h) g
    simp only [Int.cast_id] at this
    rw [← this]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have hwsum : ∑ y, w y = n := by
    rw [ofFun_mul_univSum, univSum, intCast_mul_ofFun] at hwT
    have := congrFun (ofFun_injective hwT) 0
    simpa using this
  have hu_ac (g : G) : ∑ y, u y * u (y + g) = (if g = 0 then m * m else 0) + 0 := by
    refine mul_left_cancel₀ (mul_ne_zero hn₁.ne' hn₁.ne') ?_
    calc n₁ * n₁ * ∑ y, u y * u (y + g) = ∑ y, w y * w (y + g) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [hu y, hu (y + g)]; ring
      _ = n₁ * n₁ * ((if g = 0 then m * m else 0) + 0) := by
          rw [hwac g, hnm]
          split_ifs <;> ring
  have hu_sum : ∑ y, u y = m := by
    refine mul_left_cancel₀ hn₁.ne' ?_
    calc n₁ * ∑ y, u y = ∑ y, w y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => (hu y).symm
      _ = n₁ * m := by rw [hwsum, hnm]
  have hu_ge (y : G) : -L ≤ u y := by
    have h1 := MF.cross_ge hb hs σ y
    have h2 := hu y
    rw [hw] at h2
    by_contra hlt
    have h3 : n₁ * u y ≤ n₁ * (-L - 1) := mul_le_mul_of_nonneg_left (by omega) hn₁.le
    linarith
  obtain ⟨g, hg⟩ := hpt u hu_ac hu_sum hu_ge
  have hfin : ofFun w * ofFun a = (n : ℤ[G]) * ofFun fun x => a (σ.symm x) := by
    rw [hW]
    linear_combination (ofFun fun x => a (σ.symm x)) * e2 + (μ : ℤ[G]) * e3 - (μ : ℤ[G]) * e6
  have hwg : ofFun w = (n : ℤ[G]) * single g 1 := by
    rw [← ofFun_ite, intCast_mul_ofFun]
    congr 1
    funext y
    rw [hu y, hg y, hnm]
    split_ifs <;> simp
  rw [hwg, mul_assoc, single_mul_ofFun, intCast_mul_ofFun, intCast_mul_ofFun] at hfin
  refine ⟨g, fun x => ?_⟩
  have := congrFun (ofFun_injective hfin) (t • x)
  simp only [Int.cast_id, one_mul] at this
  have hx : σ.symm (t • x) = x := by rw [← hσ, AddEquiv.symm_apply_apply]
  rw [hx] at this
  exact (mul_left_cancel₀ hn0 this).symm

open _root_.SignedDifferenceSets.Witt in
/-- A multiplier's shift lies in `(t − 1) G`: a character trivial on `(t − 1) G` has
`χ(a) = χ(g) χ(a)` and `χ(a) ≠ 0`, since `χ(a) χ(a^(−1)) = n` for `χ ≠ 1`. -/
theorem mem_range_of_mult {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0) {t : ℕ}
    (htv : Nat.Coprime t (Fintype.card G)) {g : G} (hg : ∀ x, a x = a (t • x - g)) :
    g ∈ ((t • AddMonoidHom.id G) - AddMonoidHom.id G).range := by
  classical
  by_contra hgK
  have hne : Multiplicative.ofAdd
      (QuotientAddGroup.mk g : G ⧸ ((t • AddMonoidHom.id G) - AddMonoidHom.id G).range) ≠ 1 := by
    rw [Ne, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]
    exact hgK
  have : NeZero ((Monoid.exponent (Multiplicative
      (G ⧸ ((t • AddMonoidHom.id G) - AddMonoidHom.id G).range)) : ℕ) : ℚ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (Multiplicative (G ⧸ ((t • AddMonoidHom.id G) - AddMonoidHom.id G).range))
    (AlgebraicClosure ℚ) hne
  let χ : Multiplicative G →* (AlgebraicClosure ℚ)ˣ :=
    ψ.comp (AddMonoidHom.toMultiplicative
      (QuotientAddGroup.mk' ((t • AddMonoidHom.id G) - AddMonoidHom.id G).range))
  have hχg : chiVal χ g ≠ 1 := fun h => hψ (Units.ext h)
  have hχ1 : χ ≠ 1 := fun h => hχg (by rw [h, chiVal_one])
  have hχt (x : G) : chiVal χ (t • x) = chiVal χ x := by
    have hmem : t • x - x ∈ ((t • AddMonoidHom.id G) - AddMonoidHom.id G).range :=
      ⟨x, by simp⟩
    have h1 : chiVal χ (t • x - x) = 1 := by
      simp [chiVal, χ, (QuotientAddGroup.eq_zero_iff _).2 hmem]
    rw [show t • x = (t • x - x) + x by abel, chiVal_add, h1, one_mul]
  let e : G ≃ G := (smulEquiv G htv).toEquiv.trans (Equiv.subRight g)
  have he (x : G) : e x = t • x - g := rfl
  have hS : ∑ x, (a x : AlgebraicClosure ℚ) * chiVal χ x =
      chiVal χ g * ∑ x, (a x : AlgebraicClosure ℚ) * chiVal χ x := by
    calc ∑ x, (a x : AlgebraicClosure ℚ) * chiVal χ x =
          ∑ x, (a (e x) : AlgebraicClosure ℚ) * chiVal χ (e x + g) :=
          Finset.sum_congr rfl fun x _ => by rw [he, sub_add_cancel, hχt, ← hg x]
      _ = ∑ y, (a y : AlgebraicClosure ℚ) * chiVal χ (y + g) :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [chiVal_add]; ring
  have e2 := congrArg (chiAlg χ) (ofFun_mul_ofFun_neg_of_autocorr (R := AlgebraicClosure ℚ) ha)
  simp only [map_mul, map_add, map_intCast, chiAlg_ofFun, chiAlg_univSum,
    sum_chiVal_eq_zero hχ1, mul_zero, add_zero] at e2
  have hS0 : ∑ x, (a x : AlgebraicClosure ℚ) * chiVal χ x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e2
    exact hn0 (Int.cast_eq_zero.1 e2.symm)
  exact hχg (mul_right_cancel₀ hS0 (by rw [one_mul]; exact hS.symm))

/-- The multiplier fixes a translate: `a (t x + c) = a (x + c)`. -/
theorem exists_translate_fixed_of_mult {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0) {t : ℕ}
    (htv : Nat.Coprime t (Fintype.card G)) {g : G} (hg : ∀ x, a x = a (t • x - g)) :
    ∃ c : G, ∀ x, a (t • x + c) = a (x + c) := by
  obtain ⟨h, hh⟩ := mem_range_of_mult ha hn0 htv hg
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply] at hh
  refine ⟨h, fun x => ?_⟩
  rw [hg (x + h), ← hh, smul_add]
  congr 1
  abel

end Multiplier

/-! ### Rows -/

open OrbitSearch in
/-- RM's row on `Grp ms`: `n = k − λ = q^E n'` with `q ∤ n'`, `v = q v'` with `q ∤ v'`, and
(unless `E₂ = 0`) an unramified prime `q₂ ∤ v`, `q₂ ≠ q`, `q₂^E₂ ∣ n`, with `t ≡ q₂^f₂` on
`Grp ms`; `n = n₁ m` for `n₁ = q^(E−1) q₂^E₂ > v − 2s + λ`; `t` prime to `v`,
`t ≡ q^f (mod v')`; C1 for `s`. The exhaust comes separately (`RMRow`, or split by
`CplSearch.cplExhaust_of_split`). For `decide +kernel`. -/
def RMHyps (ms : List ℕ) (k : ℕ) (lam : ℤ) (q E n' v' f q₂ E₂ f₂ m t : ℕ) (s : ℤ) : Prop :=
  IsPrimeTD q ∧ 1 ≤ E ∧ (k : ℤ) - lam = (q : ℤ) ^ E * n' ∧ n' % q ≠ 0 ∧
    ms.prod = q * v' ∧ v' % q ≠ 0 ∧
    (E₂ = 0 ∨ (IsPrimeTD q₂ ∧ q₂ ≠ q ∧ ms.prod % q₂ ≠ 0 ∧
      ∀ d ∈ ms, t % d = q₂ ^ f₂ % d)) ∧
    (k : ℤ) - lam = ((q : ℤ) ^ (E - 1) * (q₂ : ℤ) ^ E₂) * m ∧
    Nat.Coprime t ms.prod ∧ t % v' = q ^ f % v' ∧
    s * s = k + lam * ((ms.prod : ℤ) - 1) ∧
    (ms.prod : ℤ) - 2 * s + lam < (q : ℤ) ^ (E - 1) * (q₂ : ℤ) ^ E₂

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (q E n' v' f q₂ E₂ f₂ m t : ℕ) (s : ℤ) :
    Decidable (RMHyps ms k lam q E n' v' f q₂ E₂ f₂ m t s) := by
  unfold RMHyps; infer_instance

/-- `RMHyps` and the complement exhaust (classes in the order `ord`). -/
def RMRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (q E n' v' f q₂ E₂ f₂ m t : ℕ) (s : ℤ)
    (ord : List ℕ) : Prop :=
  RMHyps ms k lam q E n' v' f q₂ E₂ f₂ m t s ∧ CplSearch.cplExhaust ms k lam t s ord = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (q E n' v' f q₂ E₂ f₂ m t : ℕ) (s : ℤ)
    (ord : List ℕ) : Decidable (RMRow ms k lam q E n' v' f q₂ E₂ f₂ m t s ord) := by
  unfold RMRow; infer_instance

open OrbitSearch in
/-- `RMHyps` and the complement exhaust give no SDS: RM makes `t` a multiplier, a translate (or
its negative) with sign sum `s` is fixed by `t`, and the exhaust finds none. -/
theorem not_hasSDS_of_rmHyps {ms : List ℕ} {k : ℕ} {lam : ℤ} {q E n' v' f q₂ E₂ f₂ m t : ℕ}
    {s : ℤ} {ord : List ℕ} (h : RMHyps ms k lam q E n' v' f q₂ E₂ f₂ m t s)
    (hex : CplSearch.cplExhaust ms k lam t s ord = true) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D₀, hD₀⟩
  obtain ⟨hqp, hE, hn, hn', hv, hv', hq₂, hnm, htv, htf, hss, hL⟩ := h
  have hcard : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have hq := hqp.prime
  have hn0 : (k : ℤ) - lam ≠ 0 := by
    rw [hn]
    refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hq.ne_zero)) ?_
    intro h0
    have : n' = 0 := by exact_mod_cast h0
    rw [this, Nat.zero_mod] at hn'
    exact hn' rfl
  have hn₁ : (0 : ℤ) < (q : ℤ) ^ (E - 1) * (q₂ : ℤ) ^ E₂ := by
    rcases hq₂ with h0 | ⟨h2, -⟩
    · rw [h0, pow_zero, mul_one]
      exact pow_pos (by exact_mod_cast hq.pos) _
    · exact mul_pos (pow_pos (by exact_mod_cast hq.pos) _)
        (pow_pos (by exact_mod_cast h2.prime.pos) _)
  have hm0 : (0 : ℤ) < m := by
    have : (0 : ℤ) < (k : ℤ) - lam := by
      rw [hn]
      refine mul_pos (pow_pos (by exact_mod_cast hq.pos) _) ?_
      have : n' ≠ 0 := fun h0 => by rw [h0, Nat.zero_mod] at hn'; exact hn' rfl
      exact_mod_cast Nat.pos_of_ne_zero this
    rw [hnm] at this
    exact pos_of_mul_pos_right this hn₁.le
  have htv' : Nat.Coprime t (Fintype.card (Grp ms)) := by rw [hcard]; exact htv
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → ∑ x, (D x : ℤ) = s → False := by
    intro D hD hsD
    let σ := smulEquiv (Grp ms) htv'
    have hσ (x : Grp ms) : σ x = t • x := rfl
    have hdvd (g : Grp ms) : (q : ℤ) ^ (E - 1) * (q₂ : ℤ) ^ E₂ ∣
        ∑ h, (D (σ.symm (h + g)) : ℤ) * (D h : ℤ) - lam := by
      have h1 := pow_dvd_cross_ram (a := fun x => (D x : ℤ)) hD.autocorr hq hn
        (fun hd => hn' (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hd)))
        (by rw [hcard]; exact hv) (fun hd => hv' (Nat.mod_eq_zero_of_dvd hd)) htv' htf σ hσ g
      rcases hq₂ with h0 | ⟨h2, hne, hq₂v, htq₂⟩
      · rw [h0, pow_zero, mul_one]
        exact h1
      · have hcop : IsCoprime ((q : ℤ) ^ (E - 1)) ((q₂ : ℤ) ^ E₂) :=
          (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq h2.prime).2 hne.symm)).pow
        have hq₂n : (q₂ : ℤ) ^ E₂ ∣ (k : ℤ) - lam := ⟨(q : ℤ) ^ (E - 1) * m, by rw [hnm]; ring⟩
        have h3 := pow_dvd_cross (a := fun x => (D x : ℤ)) hD.autocorr h2.prime hq₂n
          (by
            rw [hcard]
            intro hd
            exact hq₂v (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hd)))
          σ (fun x => (hσ x).trans (Grp.nsmul_eq_of_mod ms htq₂ x)) g
        exact hcop.mul_dvd h1 h3
    obtain ⟨g, hg⟩ := exists_multiplier_of_dvd (a := fun x => (D x : ℤ)) hD.autocorr hn0 hnm hn₁
      (c := 1) (fun x => by cases D x <;> simp) hsD
      (by simp only [Nat.cast_one, one_mul, mul_one, zero_add]; rw [hcard]; exact hL)
      (pointMass_zero hm0) σ hσ hdvd
    obtain ⟨c, hc⟩ := exists_translate_fixed_of_mult (a := fun x => (D x : ℤ)) hD.autocorr hn0
      htv' hg
    refine CplSearch.cplExhaust_sound hex inst ⟨fun x => D (x + c), hD.translate c,
      fun x => sign_eq_of_cast_eq (hc x), ?_⟩
    rw [← hsD]
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl
  have hsq := hD₀.sum_sq
  rw [hcard] at hsq
  have hss' : (∑ x, (D₀ x : ℤ)) * (∑ x, (D₀ x : ℤ)) = s * s := by rw [← sq, hsq, hss]
  rcases mul_self_eq_mul_self_iff.1 hss' with h1 | h1
  · exact key D₀ hD₀ h1
  · exact key _ hD₀.neg (by simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg])

/-- An `RMRow` has no SDS. -/
theorem not_hasSDS_of_rmRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {q E n' v' f q₂ E₂ f₂ m t : ℕ}
    {s : ℤ} {ord : List ℕ} (h : RMRow ms k lam q E n' v' f q₂ E₂ f₂ m t s ord)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam :=
  not_hasSDS_of_rmHyps h.1 h.2 inst

end RM

end SignedDifferenceSets
