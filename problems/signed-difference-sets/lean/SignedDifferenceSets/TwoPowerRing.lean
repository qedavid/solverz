module

public import SignedDifferenceSets.MultiplierRam

/-!
# `ℤ[X]/(X^K + 1)`, `K = 2^m`: norm `4^e` forces `2^e` (SC2, R89)

`R = ℤ[X]/(X^K + 1)` with root `ζ` and `π = 1 + ζ`. The reduction `ε : R → ZMod 2` (`ζ ↦ 1`) has
kernel `(π)` and `π^K = 2 q` with `ε q = 1`, so `π` is a weak uniformizer (`RM.PiAdic`) and
`2 ~ π^K`. The conjugation `σ : ζ ↦ ζ^(2K−1) = ζ⁻¹` is an involution with `π ∣ σ π`, so `y` and
`σ y` have the same `π`-order; `y σ y = 4^e` makes it `eK`, i.e. `2^e ∣ y`. In integers
(`two_pow_dvd_of_negacyclic`): an antiperiodic `d` (`d (t + K) = −d t`) whose negacyclic
autocorrelation is `4^e·[i = 0]` has `2^e ∣ d t` for every `t` (2 is totally ramified in
`ℤ[ζ_{2K}]`).
-/

@[expose] public section

open Polynomial

namespace SignedDifferenceSets

namespace TwoPowerRing

/-- `X^K + 1` over `ℤ`. -/
noncomputable def f (K : ℕ) : ℤ[X] := X ^ K + C 1

/-- `ℤ[X]/(X^K + 1)`. -/
abbrev Rg (K : ℕ) : Type := AdjoinRoot (f K)

/-- The root `ζ`. -/
noncomputable abbrev z (K : ℕ) : Rg K := AdjoinRoot.root (f K)

variable {K : ℕ}

theorem z_pow : z K ^ K = -1 := by
  have h : AdjoinRoot.mk (f K) (X ^ K + C 1) = 0 := AdjoinRoot.mk_self
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem z_pow_two_mul : z K ^ (2 * K) = 1 := by
  rw [mul_comm, pow_mul, z_pow]; norm_num

theorem monic (hK : K ≠ 0) : (f K).Monic := monic_X_pow_add_C 1 hK

/-- The power basis `1, ζ, …, ζ^(K−1)`. -/
noncomputable def pb (hK : K ≠ 0) : PowerBasis ℤ (Rg K) := AdjoinRoot.powerBasis' (monic hK)

theorem pb_dim (hK : K ≠ 0) : (pb hK).dim = K := natDegree_X_pow_add_C

theorem eq_zero_of_mul (hK : K ≠ 0) {m : ℤ} (hm : m ≠ 0) {x : Rg K} (h : (m : Rg K) * x = 0) :
    x = 0 := by
  have e : (pb hK).basis.repr ((m : Rg K) * x) = m • (pb hK).basis.repr x := by
    rw [← zsmul_eq_mul, map_zsmul]
  rw [h, map_zero] at e
  refine (pb hK).basis.repr.injective ?_
  ext i
  have := DFunLike.congr_fun e i
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul] at this
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 this.symm).resolve_left hm

theorem coeff_dvd (hK : K ≠ 0) {m : ℤ} {x y : Rg K} (h : x = (m : Rg K) * y)
    (i : Fin (pb hK).dim) : m ∣ (pb hK).basis.repr x i := by
  rw [h, ← zsmul_eq_mul, map_zsmul]
  exact ⟨(pb hK).basis.repr y i, by simp⟩

/-! ### Reduction mod `π` -/

theorem eval_ε (K : ℕ) : (f K).eval₂ (Int.castRingHom (ZMod 2)) 1 = 0 := by
  simp only [f, map_one, eval₂_add, eval₂_X_pow, one_pow, eval₂_one]; decide

/-- `ζ ↦ 1` into `ZMod 2`. -/
noncomputable def ε (K : ℕ) : Rg K →+* ZMod 2 := AdjoinRoot.lift _ _ (eval_ε K)

theorem ε_z : ε K (z K) = 1 := AdjoinRoot.lift_root _

theorem ε_of (a : ℤ) : ε K (AdjoinRoot.of (f K) a) = (a : ZMod 2) := by
  simp [ε]

theorem pi_dvd_two (hE : Even K) : (1 + z K) ∣ 2 := by
  refine ⟨∑ i ∈ Finset.range K, (-z K) ^ i, ?_⟩
  have h1 := mul_neg_geom_sum (-z K) K
  have h2 : (-z K) ^ K = -1 := by rw [hE.neg_pow, z_pow]
  linear_combination (-1 : Rg K) * h1 + h2

theorem pi_dvd_iff (hE : Even K) (x : Rg K) : (1 + z K) ∣ x ↔ ε K x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_add, map_one, ε_z]
    exact mul_eq_zero_of_left (by decide) _
  · intro hx
    induction x using AdjoinRoot.induction_on with
    | ih P =>
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := (-1 : ℤ)) (p := P)
    have e1 := congrArg (AdjoinRoot.mk (f K)) hQ
    simp only [map_sub, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_neg, map_one] at e1
    have e2 : AdjoinRoot.mk (f K) P =
        AdjoinRoot.of (f K) (P.eval (-1)) + (1 + z K) * AdjoinRoot.mk (f K) Q := by
      linear_combination e1
    rw [e2, map_add, map_mul, map_add, map_one, ε_z, ε_of] at hx
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zero_mul, add_zero] at hx
    obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hx
    rw [e2, hw, map_mul]
    exact dvd_add (dvd_mul_of_dvd_left (by simpa using pi_dvd_two hE) _) (dvd_mul_right _ _)

/-- `(1 + x)^(2^(m+1)) = 1 + x^(2^(m+1)) + 2 q` with `q` odd at `x ↦ 1`. -/
theorem one_add_pow_two_pow {A : Type*} [CommRing A] (e : A →+* ZMod 2) {x : A} (hx : e x = 1) :
    ∀ m : ℕ, ∃ q : A, (1 + x) ^ 2 ^ (m + 1) = 1 + x ^ 2 ^ (m + 1) + 2 * q ∧ e q = 1
  | 0 => ⟨x, by ring, hx⟩
  | m + 1 => by
    obtain ⟨q, hq, hq1⟩ := one_add_pow_two_pow e hx m
    refine ⟨x ^ 2 ^ (m + 1) + 2 * q + 2 * q * x ^ 2 ^ (m + 1) + 2 * q ^ 2, ?_, ?_⟩
    · rw [pow_succ 2 (m + 1), pow_mul, pow_mul, hq]; ring
    · simp only [map_add, map_mul, map_pow, map_ofNat, hq1, hx, one_pow]; decide

theorem exists_q {m : ℕ} (hK : K = 2 ^ (m + 1)) :
    ∃ q : Rg K, (1 + z K) ^ K = 2 * q ∧ ε K q = 1 := by
  subst hK
  obtain ⟨q, hq, hq1⟩ := one_add_pow_two_pow (ε _) ε_z m
  exact ⟨q, by rw [hq, z_pow]; ring, hq1⟩

/-! ### `π` is a weak uniformizer -/

section Uniformizer

variable (hK : K ≠ 0) (hE : Even K) {q : Rg K} (hq : (1 + z K) ^ K = 2 * q) (hq1 : ε K q = 1)
include hK hE hq hq1

omit hK hq in
theorem not_pi_dvd_q : ¬ (1 + z K) ∣ q := by
  rw [pi_dvd_iff hE, hq1]; decide

theorem piAdic : RM.PiAdic (1 + z K) where
  prime x y h := by
    rw [pi_dvd_iff hE, map_mul] at h
    rw [pi_dvd_iff hE, pi_dvd_iff hE]
    exact mul_eq_zero.1 h
  not_dvd_one h := by
    rw [pi_dvd_iff hE, map_one] at h
    exact one_ne_zero h
  reg x h := by
    have hpow : (1 + z K) ^ K = (1 + z K) ^ (K - 1) * (1 + z K) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hK)]
    have h0 : ((2 : ℤ) : Rg K) * (q * x) = 0 := by
      have : (1 + z K) ^ K * x = 0 := by rw [hpow, mul_assoc, h, mul_zero]
      rw [hq] at this
      push_cast
      rw [← mul_assoc]; exact this
    have hqx : q * x = 0 := eq_zero_of_mul hK (by norm_num) h0
    obtain ⟨t, ht⟩ := (pi_dvd_iff hE (q - 1)).2 (by rw [map_sub, hq1, map_one, sub_self])
    linear_combination hqx - x * ht - t * h
  sep x hx := by
    by_contra hall
    push Not at hall
    have hr : (pb hK).basis.repr x ≠ 0 := fun h0 => hx ((pb hK).basis.repr.map_eq_zero_iff.1 h0)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hr
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    set N := ((pb hK).basis.repr x i).natAbs
    obtain ⟨w, hw⟩ := hall (K * (N + 1))
    have hx' : x = (((2 : ℤ) ^ (N + 1) : ℤ) : Rg K) * (q ^ (N + 1) * w) := by
      rw [hw, pow_mul, hq]; push_cast; ring
    have hd := coeff_dvd hK hx' i
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hi) (Int.natAbs_dvd_natAbs.2 hd)
    rw [Int.natAbs_pow] at hle
    have hlt : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    have h2 : (2 : ℤ).natAbs = 2 := rfl
    rw [h2] at hle
    omega

end Uniformizer

/-! ### Conjugation -/

theorem eval_σ (hK : K ≠ 0) : (f K).eval₂ (algebraMap ℤ (Rg K)) (z K ^ (2 * K - 1)) = 0 := by
  simp only [f, map_one, eval₂_add, eval₂_X_pow, eval₂_one]
  rw [← pow_mul, show (2 * K - 1) * K = K * (2 * K - 1) from mul_comm _ _, pow_mul, z_pow,
    Odd.neg_one_pow ⟨K - 1, by omega⟩]
  ring

/-- `ζ ↦ ζ^(2K−1) = ζ⁻¹`. -/
noncomputable def σ (hK : K ≠ 0) : Rg K →+* Rg K := AdjoinRoot.lift _ _ (eval_σ hK)

theorem σ_z (hK : K ≠ 0) : σ hK (z K) = z K ^ (2 * K - 1) := AdjoinRoot.lift_root _

theorem z_pow_conj (hK : K ≠ 0) (t u : ℕ) : z K ^ (t + u) * z K ^ ((2 * K - 1) * u) = z K ^ t := by
  have h1 : (2 * K - 1) * u + u = 2 * K * u := by
    rw [← Nat.succ_mul]; congr 1; omega
  have h1' : u + (2 * K - 1) * u = 2 * K * u := by rw [add_comm]; exact h1
  rw [← pow_add, add_assoc, h1', pow_add, pow_mul, z_pow_two_mul, one_pow, mul_one]

theorem σ_σ (hK : K ≠ 0) (x : Rg K) : σ hK (σ hK x) = x := by
  have h : ((σ hK).comp (σ hK)).toIntAlgHom = (RingHom.id (Rg K)).toIntAlgHom := by
    apply AdjoinRoot.algHom_ext
    change σ hK (σ hK (z K)) = z K
    rw [σ_z, map_pow, σ_z, ← pow_mul]
    have e' : (2 * K - 1) * (2 * K - 1) = 1 + 2 * K * (2 * K - 2) := by
      obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) - 2 = 2 * j by omega]
      ring
    rw [e', pow_add, pow_mul, z_pow_two_mul, one_pow, mul_one, pow_one]
  exact DFunLike.congr_fun h x

/-! ### `y σ y = 4^e` gives `2^e ∣ y` -/

theorem two_pow_dvd {m : ℕ} (hK : K = 2 ^ (m + 1)) {e : ℕ} {y : Rg K} (hK0 : K ≠ 0)
    (hy : y * σ hK0 y = 4 ^ e) : (2 : Rg K) ^ e ∣ y := by
  have hE : Even K := ⟨2 ^ m, by rw [hK, pow_succ]; ring⟩
  obtain ⟨q, hq, hq1⟩ := exists_q hK
  have hP := piAdic hK0 hE hq hq1
  set π := 1 + z K
  have h4 : (4 : Rg K) ^ e ≠ 0 := by
    intro h0
    have h1 : (1 : Rg K) = 0 := eq_zero_of_mul hK0 (m := 4 ^ e) (by positivity)
      (by push_cast; rw [h0, zero_mul])
    exact hP.not_dvd_one (by rw [h1]; exact dvd_zero _)
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_mul] at hy; exact h4 hy.symm
  have hsy0 : σ hK0 y ≠ 0 := by intro h0; rw [h0, mul_zero] at hy; exact h4 hy.symm
  obtain ⟨a, y1, hya, hy1⟩ := hP.exists_split hy0
  obtain ⟨c, y2, hyc, hy2⟩ := hP.exists_split hsy0
  have hσπ : π ∣ σ hK0 π := by
    rw [pi_dvd_iff hE]
    simp only [π, map_add, map_one, σ_z, map_pow, ε_z, one_pow]; decide
  have hmap (r : ℕ) {w : Rg K} (hw : π ^ r ∣ w) : π ^ r ∣ σ hK0 w := by
    obtain ⟨t, rfl⟩ := hw
    rw [map_mul, map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hσπ r) _
  have hac : a ≤ c := hP.le_of_pow_dvd hy2 (by
    rw [← hyc]; exact hmap a (by rw [hya]; exact dvd_mul_right _ _))
  have hca : c ≤ a := hP.le_of_pow_dvd hy1 (by
    rw [← hya, ← σ_σ hK0 y]; exact hmap c (by rw [hyc]; exact dvd_mul_right _ _))
  have hnq : ∀ n : ℕ, ¬ π ∣ q ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact hP.not_dvd_one
    | succ n ih =>
      intro hd
      rw [pow_succ] at hd
      exact (hP.prime _ _ hd).elim ih (not_pi_dvd_q hE hq1)
  have hnot : ¬ π ∣ y1 * y2 * q ^ (2 * e) := by
    intro hd
    rcases hP.prime _ _ hd with hd | hd
    · exact (hP.prime _ _ hd).elim hy1 hy2
    · exact hnq _ hd
  have heq : π ^ (a + c) * (y1 * y2 * q ^ (2 * e)) = π ^ (K * (2 * e)) * 1 := by
    have h0 : y * σ hK0 y = (π ^ a * y1) * (π ^ c * y2) := by rw [← hya, ← hyc]
    have h1 : π ^ (a + c) * (y1 * y2) = 4 ^ e := by rw [← hy, h0]; ring
    have h2 : π ^ (K * (2 * e)) = (2 * q) ^ (2 * e) := by rw [pow_mul, hq]
    have h3 : (2 * q) ^ (2 * e) = 4 ^ e * q ^ (2 * e) := by rw [mul_pow, pow_mul]; norm_num
    linear_combination q ^ (2 * e) * h1 - h2 - h3
  have hval : a + c = K * (2 * e) :=
    le_antisymm (hP.le_of_pow_dvd hP.not_dvd_one ⟨_, heq.symm⟩)
      (hP.le_of_pow_dvd hnot ⟨1, heq⟩)
  have ha : a = K * e := by
    have : K * (2 * e) = 2 * (K * e) := by ring
    omega
  refine ⟨q ^ e * y1, ?_⟩
  rw [hya, ha, pow_mul, hq, mul_pow]; ring

/-! ### Integers: antiperiodic vectors -/

theorem dvd_of_antiperiodic {K : ℕ} (hK : 0 < K) {d : ℕ → ℤ} {a : ℤ}
    (hanti : ∀ t, d (t + K) = -d t) (h : ∀ t < K, a ∣ d t) (t : ℕ) : a ∣ d t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < K
    · exact h t ht
    · have e := hanti (t - K)
      rw [Nat.sub_add_cancel (by omega)] at e
      rw [e]
      exact (ih (t - K) (by omega)).neg_right

theorem window (hK : K ≠ 0) {d : ℕ → ℤ} (hanti : ∀ t, d (t + K) = -d t) (u : ℕ) :
    ∑ t ∈ Finset.range K, (d (t + u) : Rg K) * z K ^ (t + u) =
      ∑ t ∈ Finset.range K, (d t : Rg K) * z K ^ t := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [← ih]
    obtain ⟨j, hj⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    have A := Finset.sum_range_succ (fun t => (d (t + (u + 1)) : Rg K) * z K ^ (t + (u + 1))) j
    have B := Finset.sum_range_succ' (fun t => (d (t + u) : Rg K) * z K ^ (t + u)) j
    rw [← hj] at A B
    rw [A, B]
    have h1 : d (j + (u + 1)) = -d u := by rw [show j + (u + 1) = u + K by omega, hanti]
    have h2 : z K ^ (j + (u + 1)) = -z K ^ u := by
      rw [show j + (u + 1) = u + K by omega, pow_add, z_pow, mul_neg_one]
    rw [h1, h2]
    have h3 : ∀ t, t + 1 + u = t + (u + 1) := fun t => by omega
    simp only [h3, zero_add]
    push_cast
    ring

theorem two_pow_dvd_ring {m : ℕ} {e : ℕ} {d : ℕ → ℤ} (hanti : ∀ t, d (t + 2 ^ (m + 1)) = -d t)
    (hac : ∀ i < 2 ^ (m + 1), ∑ u ∈ Finset.range (2 ^ (m + 1)), d u * d (u + i) =
      if i = 0 then 4 ^ e else 0) (t : ℕ) : (2 : ℤ) ^ e ∣ d t := by
  set K := 2 ^ (m + 1) with hKdef
  have hK0 : K ≠ 0 := by positivity
  set y : Rg K := ∑ t ∈ Finset.range K, (d t : Rg K) * z K ^ t
  have hσy : σ hK0 y = ∑ u ∈ Finset.range K, (d u : Rg K) * z K ^ ((2 * K - 1) * u) := by
    simp only [y, map_sum, map_mul, map_intCast, map_pow, σ_z, ← pow_mul]
  have key : y * σ hK0 y = 4 ^ e := by
    rw [hσy, Finset.mul_sum]
    calc ∑ u ∈ Finset.range K, y * ((d u : Rg K) * z K ^ ((2 * K - 1) * u))
        = ∑ u ∈ Finset.range K, ∑ t ∈ Finset.range K,
            ((d u * d (u + t) : ℤ) : Rg K) * z K ^ t := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hw := window hK0 (d := d) hanti u
          rw [show y = ∑ t ∈ Finset.range K, (d (t + u) : Rg K) * z K ^ (t + u) from hw.symm,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← z_pow_conj hK0 t u, add_comm u t]
          push_cast; ring
      _ = ∑ t ∈ Finset.range K,
            (((∑ u ∈ Finset.range K, d u * d (u + t)) : ℤ) : Rg K) * z K ^ t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          push_cast; rw [Finset.sum_mul]
      _ = 4 ^ e := by
          rw [Finset.sum_congr rfl fun t ht => by rw [hac t (Finset.mem_range.1 ht)]]
          rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb])
            (fun h => absurd (Finset.mem_range.2 (by positivity)) h)]
          simp
  obtain ⟨w, hw⟩ := two_pow_dvd hKdef hK0 key
  have hyb : y = (pb hK0).basis.equivFun.symm (fun i => d i) := by
    rw [Module.Basis.equivFun_symm_apply]
    have hr : Finset.range K = Finset.range (pb hK0).dim := by rw [pb_dim]
    simp only [y, hr]
    rw [Finset.sum_range (fun t => (d t : Rg K) * z K ^ t)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.coe_basis, zsmul_eq_mul]
    rfl
  refine dvd_of_antiperiodic (by positivity) hanti (fun t ht => ?_) t
  have hd := coeff_dvd hK0 (m := 2 ^ e) (x := y) (y := w) (by rw [hw]; push_cast; ring)
    ⟨t, by rw [pb_dim]; exact ht⟩
  have hc : (pb hK0).basis.repr y ⟨t, by rw [pb_dim]; exact ht⟩ = d t := by
    rw [hyb, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rwa [hc] at hd

/-- 2 is totally ramified in `ℤ[ζ_{2K}]`, `K = 2^m`: an antiperiodic `d` (`d (t + K) = −d t`)
with negacyclic autocorrelation `4^e·[i = 0]` (`i < K`) has `2^e ∣ d t`. -/
theorem two_pow_dvd_of_negacyclic {m e : ℕ} {d : ℕ → ℤ} (hanti : ∀ t, d (t + 2 ^ m) = -d t)
    (hac : ∀ i < 2 ^ m, ∑ u ∈ Finset.range (2 ^ m), d u * d (u + i) =
      if i = 0 then 4 ^ e else 0) (t : ℕ) : (2 : ℤ) ^ e ∣ d t := by
  rcases m with _ | m
  · have h0 := hac 0 (by norm_num)
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, add_zero, ite_true] at h0
    refine dvd_of_antiperiodic one_pos (by simpa using hanti) (fun t ht => ?_) t
    obtain rfl : t = 0 := by omega
    have h1 : (d 0).natAbs * (d 0).natAbs = 2 ^ e * 2 ^ e := by
      have := congrArg Int.natAbs h0
      rw [Int.natAbs_mul, Int.natAbs_pow] at this
      rw [this, ← mul_pow]; rfl
    have h2 : (d 0).natAbs = 2 ^ e := Nat.mul_self_inj.1 h1
    exact Int.natAbs_dvd_natAbs.1 (by rw [h2, Int.natAbs_pow]; rfl)
  · exact two_pow_dvd_ring hanti hac t

end TwoPowerRing

end SignedDifferenceSets
