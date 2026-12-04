module

public import SignedDifferenceSets.MultiplierPartial

/-!
# The multiplier defect on `G` itself (G2 angle A, the Second Multiplier Theorem)

Let `D` be an SDS (v, k, λ) on `G` with sign sum `s > 0`, `n = k − λ = n₁ m`, `|G|` prime to
`n₁` (not to `n`), `t` prime to `|G|` and a power of each prime of `n₁` on `G`. Then
`W = D^(t) D^(−1) − λ G` is divisible by `n₁` (`pow_dvd_cross`, which asks only `q ∤ |G|`), and
`R = W / n₁` has `R R^(−1) = m²`, `Σ R = m`; the complement `1 − D ≥ 0` gives
`n₁ R ≥ −(v − 2s + λ)`, so `v − 2s + λ < n₁` forces `R ≥ 0`, a point mass `m [g]`, and
`D x = D (t x − g)` (`exists_multiplier_of_defect`, the proof of `MF.exists_multiplier_of_partial`
with its coprimality weakened). `g ∈ (t − 1) G` (`exists_translate_fixed_of_shift`): the sums
`b y = Σ_x D (y + (t − 1) x)` are `g`-periodic, and their autocorrelation at `g` would lose the
`n` it has at `0`. So a translate of `D` is fixed by `x ↦ t x`
(`IsSDS.exists_fixed_of_defect`). Credit: Hall, Menon (Second Multiplier Theorem, applied to the
multiset `G − D` with `λ' = v − 2s + λ`), McFarland 1970; review R74.
-/

@[expose] public section

open AddMonoidAlgebra

namespace SignedDifferenceSets

namespace Defect

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A point mass from `u ≥ 0` (MF's `PointMass` at `L = 0`). -/
theorem pointMass_zero {m : ℤ} (hm : 0 < m) : MF.PointMass G m 0 := by
  intro u hac hsum hge
  refine MF.exists_eq_ite_of_nonneg (fun y => by simpa using hge y) hsum ?_ hm
  have := hac 0
  simpa using this

/-- The multiplier defect: `t` is a multiplier, `a x = a (t x − g)`, when `|G|` is prime to `n₁`
only (MF with `L = 0` and its coprimality weakened from `n` to `n₁`). -/
theorem exists_multiplier_of_defect {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0)
    {n₁ m : ℤ} (hnm : n = n₁ * m) (hn₁ : 0 < n₁) (hm : 0 < m)
    (hcop : IsCoprime (Fintype.card G : ℤ) n₁)
    (hb : ∀ x, |a x| ≤ 1) {s : ℤ} (hs : ∑ x, a x = s)
    (hL : (Fintype.card G : ℤ) - 2 * s + μ < n₁) {t : ℕ} (htv : Nat.Coprime t (Fintype.card G))
    (ht : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n₁ → ∃ f : ℕ, ∀ x : G, t • x = p ^ f • x) :
    ∃ g : G, ∀ x, a x = a (t • x - g) := by
  have hpt := pointMass_zero (G := G) hm
  have hinj : Function.Injective fun x : G => t • x := by
    simpa only [natCast_zsmul] using
      zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 htv)
  let σ : G ≃+ G := AddEquiv.ofBijective (AddMonoidHom.mk' (fun x : G => t • x) (smul_add t))
    (Finite.injective_iff_bijective.1 hinj)
  have hσ (x : G) : σ x = t • x := rfl
  have ha' := autocorr_comp ha σ.symm
  obtain ⟨w, hw⟩ : ∃ w : G → ℤ, w = fun g => ∑ h, a (σ.symm (h + g)) * a h - μ := ⟨_, rfl⟩
  have hn₁n : n₁ ∣ n := ⟨m, hnm⟩
  have hnw (g : G) : n₁ ∣ w g := by
    rw [hw]
    refine dvd_of_forall_prime_pow_dvd hn₁.ne' fun q hq hqn₁ => ?_
    have hqn : (q : ℤ) ∣ n := hqn₁.trans hn₁n
    have hqv : ¬ (q : ℤ) ∣ Fintype.card G := fun h => hq.one_lt.ne' (by
      have := Int.isUnit_iff_natAbs_eq.1 (hcop.isUnit_of_dvd' h hqn₁)
      simpa using this)
    obtain ⟨f, hf⟩ := ht q hq hqn₁
    refine ⟨n.natAbs.factorization q,
      pow_dvd_cross ha hq ?_ hqv σ (fun x => (hσ x).trans (hf x)) g, fun h => ?_⟩
    · exact_mod_cast Int.natCast_dvd.2 (Nat.ordProj_dvd n.natAbs q)
    · exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.2 hn0) hq
        (Int.natCast_dvd.1 (by exact_mod_cast h.trans hn₁n))
  have hnw' (g : G) : ∃ c, w g = n₁ * c := hnw g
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
  have hu_ge (y : G) : -0 ≤ u y := by
    have h1 := MF.cross_ge (c := 1) (by simpa using hb) hs σ y
    have h2 := hu y
    rw [hw] at h2
    by_contra hlt
    have h3 : n₁ * u y ≤ n₁ * (-0 - 1) := mul_le_mul_of_nonneg_left (by omega) hn₁.le
    push_cast at h1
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

/-- `g ∈ (t − 1) G` when `a x = a (t x − g)` and `n ≠ 0`; then the translate by a preimage is
fixed by `x ↦ t x`. -/
theorem exists_translate_fixed_of_shift {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0) {t : ℕ}
    (htv : Nat.Coprime t (Fintype.card G)) {g : G} (hg : ∀ x, a x = a (t • x - g)) :
    ∃ c₀ : G, ∀ x, a (t • x + c₀) = a (x + c₀) := by
  let ψ : G → G := fun x => t • x - x
  have hψadd (x z : G) : ψ (x + z) = ψ x + ψ z := by
    simp only [ψ, smul_add]; abel
  have hbij : Function.Bijective fun x : G => t • x :=
    Finite.injective_iff_bijective.1 (by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 htv))
  suffices hz : ∃ z, ψ z = g by
    obtain ⟨z, hz⟩ := hz
    refine ⟨z, fun x => ?_⟩
    rw [hg (x + z), smul_add, ← hz]
    congr 1
    simp only [ψ]; abel
  by_contra hno
  simp only [not_exists] at hno
  let b : G → ℤ := fun y => ∑ x, a (y + ψ x)
  have hb_per (y z : G) : b (y + ψ z) = b y := by
    simp only [b]
    exact Fintype.sum_equiv (Equiv.addRight z) _ _ (fun x => by
      simp only [Equiv.coe_addRight, hψadd, add_assoc, add_comm (ψ z)])
  have hb_g (y : G) : b (y + g) = b y := by
    have h1 : b (y + g) = b (t • (y + g) - g) := by
      simp only [b]
      calc ∑ x, a (y + g + ψ x) = ∑ x, a (t • (y + g + ψ x) - g) :=
            Finset.sum_congr rfl fun x _ => hg _
        _ = ∑ x, a (t • (y + g) - g + ψ (t • x)) :=
            Finset.sum_congr rfl fun x _ => by
              congr 1
              simp only [ψ, smul_add, smul_sub]; abel
        _ = ∑ x, a (t • (y + g) - g + ψ x) :=
            hbij.sum_comp (fun x => a (t • (y + g) - g + ψ x))
    rw [h1, show t • (y + g) - g = y + ψ (y + g) by simp only [ψ]; abel, hb_per]
  -- autocorrelation of `b`
  have hcorr (h : G) : ∑ y, b y * b (y + h) =
      ∑ x, ∑ x', ((if h + ψ x' - ψ x = 0 then n else 0) + μ) := by
    simp only [b, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← ha (h + ψ x' - ψ x)]
    exact Fintype.sum_equiv (Equiv.addRight (ψ x)) _ _ (fun y => by
      simp only [Equiv.coe_addRight]
      congr 2
      abel)
  have hg0 : ∑ y, b y * b (y + g) = ∑ y, b y * b (y + 0) := by
    simp only [hb_g, add_zero]
  rw [hcorr, hcorr] at hg0
  have hzero (x x' : G) : (if g + ψ x' - ψ x = 0 then n else 0) = 0 := by
    split_ifs with h
    · have h1 : g = ψ x - ψ x' := eq_sub_of_add_eq (sub_eq_zero.1 h)
      exact absurd (by rw [h1]; simp only [ψ, smul_sub]; abel) (hno (x - x'))
    · rfl
  have e1 : ∑ x, ∑ x', ((if g + ψ x' - ψ x = 0 then n else 0) + μ) = ∑ x : G, ∑ x' : G, μ := by
    simp only [hzero, zero_add]
  have e2 : ∑ x, ∑ x', ((if 0 + ψ x' - ψ x = 0 then n else 0) + μ) =
      n * ∑ x, ∑ x', (if ψ x' = ψ x then (1 : ℤ) else 0) + ∑ x : G, ∑ x' : G, μ := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum, zero_add, sub_eq_zero]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    split_ifs <;> simp
  have hP : 0 < ∑ x, ∑ x', (if ψ x' = ψ x then (1 : ℤ) else 0) := by
    have h1 : (1 : ℤ) ≤ ∑ x', (if ψ x' = ψ (0 : G) then (1 : ℤ) else 0) := by
      have := Finset.single_le_sum (f := fun x' => if ψ x' = ψ (0 : G) then (1 : ℤ) else 0)
        (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ (0 : G))
      simpa using this
    have h2 := Finset.single_le_sum (f := fun x => ∑ x', if ψ x' = ψ x then (1 : ℤ) else 0)
      (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ (0 : G))
    omega
  rw [e1, e2] at hg0
  have : n * ∑ x, ∑ x', (if ψ x' = ψ x then (1 : ℤ) else 0) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hn0 h
  · omega

end Defect

section SDS

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- G2's A2: with `s > 0`, `s² = k + λ (v − 1)`, `k − λ = n₁ m`, `|G|` prime to `n₁` and
`v − 2s + λ < n₁`, some SDS with the same parameters is fixed by `x ↦ t x` (a translate of `±D`),
for every `t` prime to `|G|` that is a power of each prime of `n₁` on `G`. -/
theorem IsSDS.exists_fixed_of_defect (hD : IsSDS k lam D) {n₁ m : ℤ}
    (hnm : (k : ℤ) - lam = n₁ * m) (hn₁ : 0 < n₁) (hm : 0 < m)
    (hcop : IsCoprime (Fintype.card G : ℤ) n₁) {s : ℤ}
    (hss : s * s = k + lam * ((Fintype.card G : ℤ) - 1))
    (hL : (Fintype.card G : ℤ) - 2 * s + lam < n₁) {t : ℕ} (htv : Nat.Coprime t (Fintype.card G))
    (ht : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n₁ → ∃ f : ℕ, ∀ x : G, t • x = p ^ f • x) :
    ∃ D' : G → SignType, IsSDS k lam D' ∧ ∀ x, D' (t • x) = D' x := by
  classical
  obtain ⟨E, hE, hEs⟩ : ∃ E : G → SignType, IsSDS k lam E ∧ ∑ x, (E x : ℤ) = s := by
    have h := hD.sum_sq
    have h2 : (∑ x, (D x : ℤ)) * (∑ x, (D x : ℤ)) = s * s := by rw [← sq, h, hss]
    rcases mul_self_eq_mul_self_iff.1 h2 with h1 | h1
    · exact ⟨D, hD, h1⟩
    · exact ⟨_, hD.neg, by simp only [SignType.coe_neg, Finset.sum_neg_distrib, h1, neg_neg]⟩
  have ha := hE.autocorr
  have hn0 : (k : ℤ) - lam ≠ 0 := by rw [hnm]; positivity
  obtain ⟨g, hg⟩ := Defect.exists_multiplier_of_defect (a := fun x => (E x : ℤ)) ha hn0 hnm hn₁
    hm hcop (fun x => by cases E x <;> simp) hEs hL htv ht
  obtain ⟨c₀, hc₀⟩ := Defect.exists_translate_fixed_of_shift ha hn0 htv hg
  exact ⟨fun x => E (x + c₀), hE.translate c₀, fun x => sign_eq_of_cast_eq (hc₀ x)⟩

end SDS

end SignedDifferenceSets
