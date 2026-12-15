module

public import SignedDifferenceSets.MultiplierDefect
public import SignedDifferenceSets.Complement

/-!
# P2, general form: the point-mass lemma (C65, C92)

`pointmass` (Lemma pointmass): an SDS `D`, `n = k − λ = n₁ m`, `t` prime to `v` and
`n₁ ∣ W(g) = ∑ₓ D x D (t x − g) − λ` for every `g` (the coefficients of `D^(t) D^(−1) − λ G`).
If `n₁ > v − 2s + λ`, then `D x = D (t x − g)` (that is, `D^(t) = [g] D`) for some
`g ∈ (t − 1) G`, and a translate of `D` is fixed by `x ↦ t x`. The paper's `s ≥ 0` is not needed.

`exists_multiplier_of_dvd_W` is `Defect.exists_multiplier_of_defect` with its divisibility step
(from `gcd(v, n₁) = 1` and `t ≡ q^f`) replaced by the hypothesis `n₁ ∣ W`; the proof is copied.
-/

@[expose] public section

open AddMonoidAlgebra

namespace SignedDifferenceSets.General

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The positivity step: `n₁ ∣ W` and `v − 2s + μ < n₁` give `a x = a (t x − g)`. -/
theorem exists_multiplier_of_dvd_W {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0)
    {n₁ m : ℤ} (hnm : n = n₁ * m) (hn₁ : 0 < n₁) (hm : 0 < m)
    (hb : ∀ x, |a x| ≤ 1) {s : ℤ} (hs : ∑ x, a x = s)
    (hL : (Fintype.card G : ℤ) - 2 * s + μ < n₁) {t : ℕ} (htv : Nat.Coprime t (Fintype.card G))
    (hW : ∀ g, n₁ ∣ ∑ x, a x * a (t • x - g) - μ) :
    ∃ g : G, ∀ x, a x = a (t • x - g) := by
  have hpt := Defect.pointMass_zero (G := G) hm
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
    change n₁ ∣ ∑ h, a (σ.symm (h + g)) * a h - μ
    have e : ∑ h, a (σ.symm (h + g)) * a h = ∑ x, a x * a (t • x - g) := by
      refine (Fintype.sum_equiv (σ.toEquiv.trans (Equiv.subRight g)) _ _ fun x => ?_).symm
      change a x * a (t • x - g) = a (σ.symm (σ x - g + g)) * a (σ x - g)
      rw [sub_add_cancel, AddEquiv.symm_apply_apply, hσ]
    rw [e]
    exact hW g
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

variable {k : ℕ} {lam : ℤ} {D : G → SignType}

omit [DecidableEq G] in
/-- Lemma pointmass (C65, C92): `n = k − λ = n₁ m`, `t` prime to `v`, `n₁` divides every
coefficient `W(g) = ∑ₓ D x D (t x − g) − λ` of `D^(t) D^(−1) − λ G`, and `n₁ > v − 2s + λ`.
Then `D^(t) = [g] D` (`D x = D (t x − g)`) with `g ∈ (t − 1) G`, and a translate of `D` is
fixed by `x ↦ t x`. -/
theorem pointmass (hD : IsSDS k lam D) {n₁ m : ℤ} (hnm : (k : ℤ) - lam = n₁ * m) {t : ℕ}
    (htv : Nat.Coprime t (Fintype.card G))
    (hW : ∀ g, n₁ ∣ ∑ x, (D x : ℤ) * D (t • x - g) - lam)
    (hL : (Fintype.card G : ℤ) - 2 * ∑ x, (D x : ℤ) + lam < n₁) :
    (∃ g : G, (∃ x₀ : G, g = t • x₀ - x₀) ∧ ∀ x, D x = D (t • x - g)) ∧
      ∃ c : G, ∀ x, D (t • x + c) = D (x + c) := by
  classical
  by_cases hconst : ∀ x, D x = D 0
  · exact ⟨⟨0, ⟨0, by simp⟩, fun x => by rw [hconst x, hconst (t • x - 0)]⟩,
      0, fun x => by rw [hconst (t • x + 0), hconst (x + 0)]⟩
  obtain ⟨x₁, hx₁⟩ := not_forall.1 hconst
  have hx₁0 : x₁ ≠ 0 := by rintro rfl; exact hx₁ rfl
  set a : G → ℤ := fun x => (D x : ℤ) with ha_def
  have ha := hD.autocorr
  -- `n > 0`: `∑ (D h − D (h + x₁))² = 2 n`, and the term at `0` is positive
  have e2 := ha 0
  rw [ite_eq_left rfl] at e2
  have e2' : ∑ h, a h * a h = (k : ℤ) - lam + lam := by
    rw [← e2]; exact Finset.sum_congr rfl fun h _ => by rw [add_zero]
  have e3 := ha x₁
  rw [ite_eq_right hx₁0, zero_add] at e3
  have e1 : ∑ h, a (h + x₁) * a (h + x₁) = ∑ h, a h * a h :=
    Fintype.sum_equiv (Equiv.addRight x₁) _ _ fun _ => rfl
  have hsq : ∑ h, (a h - a (h + x₁)) ^ 2 = 2 * ((k : ℤ) - lam) := by
    calc ∑ h, (a h - a (h + x₁)) ^ 2
        = ∑ h, (a h * a h + a (h + x₁) * a (h + x₁) - 2 * (a h * a (h + x₁))) :=
          Finset.sum_congr rfl fun h _ => by ring
      _ = 2 * ((k : ℤ) - lam) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2']
          change ((k : ℤ) - lam + lam) + ((k : ℤ) - lam + lam) -
            2 * ∑ h, (D h : ℤ) * (D (h + x₁) : ℤ) = _
          rw [e3]
          ring
  have hpos0 : 0 < (a 0 - a (0 + x₁)) ^ 2 := by
    rw [zero_add]
    have : a 0 ≠ a x₁ := fun h => hx₁ (sign_eq_of_cast_eq h).symm
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 this)))
  have hle : (a 0 - a (0 + x₁)) ^ 2 ≤ ∑ h, (a h - a (h + x₁)) ^ 2 :=
    Finset.single_le_sum (f := fun h => (a h - a (h + x₁)) ^ 2)
      (fun h _ => sq_nonneg _) (Finset.mem_univ 0)
  have hn : 0 < (k : ℤ) - lam := by linarith
  -- `v − 2s + λ ≥ 0`: the autocorrelation of `1 − D ≥ 0`
  have hμ' : 0 ≤ (Fintype.card G : ℤ) - 2 * ∑ x, (D x : ℤ) + lam := by
    rw [← hD.pairCount_compl hx₁0]
    exact pairCount_nonneg (fun x => by unfold compl; cases D x <;> simp)
      (fun x => by unfold compl; cases D x <;> simp) x₁
  have hn₁ : 0 < n₁ := by linarith
  have hm : 0 < m := by
    rcases lt_or_ge 0 m with h | h
    · exact h
    · nlinarith
  have hn0 : (k : ℤ) - lam ≠ 0 := hn.ne'
  have hb : ∀ x, |a x| ≤ 1 := fun x => by simp only [ha_def]; cases D x <;> simp
  obtain ⟨g, hg⟩ := exists_multiplier_of_dvd_W (a := a) ha hn0 hnm hn₁ hm hb rfl hL htv hW
  obtain ⟨c₀, hc₀⟩ := Defect.exists_translate_fixed_of_shift (a := a) ha hn0 htv hg
  have hbij : Function.Bijective fun x : G => t • x :=
    Finite.injective_iff_bijective.1 (by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 htv))
  -- `g = (t − 1) c₀`: otherwise `g − (t − 1) c₀` is a nonzero period of `a`
  set δ : G := g - (t • c₀ - c₀) with hδ
  have hper : ∀ z, a z = a (z + δ) := by
    intro z
    obtain ⟨y, hy⟩ := hbij.2 (z + g)
    have hy' : t • y = z + g := hy
    have h1 := hg y
    have h2 := hc₀ (y - c₀)
    rw [show y - c₀ + c₀ = y by abel] at h2
    have hz : z = t • y - g := eq_sub_of_add_eq hy'.symm
    have hz' : z + δ = t • (y - c₀) + c₀ := by rw [hz, hδ, smul_sub]; abel
    rw [hz', h2, h1, ← hz]
  have hδ0 : δ = 0 := by
    by_contra hne
    have e := ha δ
    rw [ite_eq_right hne, zero_add] at e
    have e' : ∑ h, a h * a (h + δ) = ∑ h, a h * a h :=
      Finset.sum_congr rfl fun h _ => by rw [← hper h]
    change ∑ h, a h * a (h + δ) = lam at e
    rw [e', e2'] at e
    exact hn0 (by linarith)
  refine ⟨⟨g, ⟨c₀, ?_⟩, fun x => sign_eq_of_cast_eq (hg x)⟩, c₀,
    fun x => sign_eq_of_cast_eq (hc₀ x)⟩
  rw [hδ, sub_eq_zero] at hδ0
  exact hδ0

end SignedDifferenceSets.General
