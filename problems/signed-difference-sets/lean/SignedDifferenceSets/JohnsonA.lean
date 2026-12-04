module

public import SignedDifferenceSets.General.RamifiedTwo
public import SignedDifferenceSets.General.Cyclo
public import SignedDifferenceSets.OrbitSearchSplit

/-!
# P2, Remark johnsonA: Johnson's Theorem A, clause (a)

The signed form of Gordon and Schmidt's Theorem 3.1 with Johnson's size condition `β`.
- `neg_beta_le`: every coefficient of `W = D^(t) D^(−1) − λ G` is at least
  `−β`, `β = λ + min(k, v − |s|) − |s|` (`beta`); `pointmass_beta`: `n₁ ∣ W`, `0 < n₁`, `n₁ > β`
  make `t` a multiplier fixing a translate (`General.pointmass` with `β` for `v − 2s + λ`).
- `pow_dvd_cross_of_field`: the divisibility step at one prime `q`, for every `v_q(v)`: if `t` or
  `−1` is a power of `q` modulo the part `e'` of `exp G` prime to `q`, then
  `q^max(0, v_q(n) − v_q(v))` divides `W`. Characters take values in
  `𝔸 = 𝕎 k [X] / Φ_(q^(b+1))` (`Cyc`), where `π = ζ − 1` is a weak uniformizer (`RM.PiAdic`) and
  `q ~ π^φ` (`General.cyclo_cert`). For `t ≡ q^f` the ring map `σ_t` (Frobenius`^f`, `ζ ↦ ζ^t`)
  gives `n ∣ σ_t(χ a) χ(a^(−1))` (`RM.PiAdic.dvd_map_mul`); for `−1 ≡ q^f` the map
  `σ_(−1)` exchanges `χ a` and `χ(a^(−1))`, so each has half the order of `n`
  (`piAdic_half`) and `n ∣ χ^t(a) χ(a^(−1))`. Fourier inversion gives `n ∣ v W(g)`.
- `johnsonM`: Johnson's `M_t`, the product over the `t`-good primes (`IsGood`);
  `IsSDS.exists_fixed_of_johnsonM` (**Theorem A (a)**): `M_t > β` makes `t` a multiplier,
  `D^(t) = [g] D` with `g ∈ (t − 1) G`, and a translate of `D` is fixed by `x ↦ t x`.
- `not_hasSDS_of_dvd_W`, `pow_dvd_W_row`: the row form with the orbit exhaust
  (`JohnsonARows`).
Credit: Johnson (dataset v1.1, 2026-11-29, informal), Gordon and Schmidt (Thm. 3.1); review R120.
-/

@[expose] public section

open AddMonoidAlgebra Polynomial

namespace SignedDifferenceSets.JohnsonA

open RM (PiAdic)

/-! ### The bound `−β` and the point-mass lemma with `β` -/

section Beta

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Johnson's constant `β = λ + min(k, v − |s|) − |s|`. -/
def beta (v k : ℕ) (lam s : ℤ) : ℤ := lam + min (k : ℤ) ((v : ℤ) - |s|) - |s|

/-- The four pointwise bounds for a product of two signs. -/
theorem sign_mul_bounds (a b : SignType) :
    -(|(a : ℤ)| - a + (|(b : ℤ)| - b)) ≤ 2 * ((a : ℤ) * b) ∧
      -(|(a : ℤ)| + a + (|(b : ℤ)| + b)) ≤ 2 * ((a : ℤ) * b) ∧
      (a : ℤ) + b - 1 ≤ (a : ℤ) * b ∧ -(a : ℤ) - b - 1 ≤ (a : ℤ) * b := by
  cases a <;> cases b <;> norm_num

omit [AddCommGroup G] in
/-- The bound `−β`: for a bijection `σ`, `∑ₓ D x D (σ x) − λ ≥ −β`. Each product `−1` has a
factor `−1` and one `+1`, so there are at most `k − |s|` of them; and `(1 ∓ D)(1 ∓ D ∘ σ) ≥ 0`
gives the bound `2|s| − v` of `G − D`. -/
theorem neg_beta_le (D : G → SignType) {k : ℕ} {lam : ℤ}
    (hk : ∑ x, |(D x : ℤ)| = k) {σ : G → G} (hσ : Function.Bijective σ) :
    -beta (Fintype.card G) k lam (∑ x, (D x : ℤ)) ≤ ∑ x, (D x : ℤ) * D (σ x) - lam := by
  set s := ∑ x, (D x : ℤ)
  set A := ∑ x, (D x : ℤ) * D (σ x)
  have hk' : ∑ x, |(D (σ x) : ℤ)| = k := by rw [← hk]; exact hσ.sum_comp fun x => |(D x : ℤ)|
  have hs' : ∑ x, (D (σ x) : ℤ) = s := hσ.sum_comp fun x => (D x : ℤ)
  have hv : ∑ _x : G, (1 : ℤ) = Fintype.card G := by simp
  have h1 : 2 * s - 2 * k ≤ 2 * A := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => (sign_mul_bounds (D x) (D (σ x))).1
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hk, hk', hs'] at this
    linarith
  have h2 : -2 * s - 2 * k ≤ 2 * A := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      (sign_mul_bounds (D x) (D (σ x))).2.1
    simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hk, hk',
      hs'] at this
    linarith
  have h3 : 2 * s - Fintype.card G ≤ A := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      (sign_mul_bounds (D x) (D (σ x))).2.2.1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs', hv] at this
    linarith
  have h4 : -2 * s - Fintype.card G ≤ A := by
    have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      (sign_mul_bounds (D x) (D (σ x))).2.2.2
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, hs', hv] at this
    linarith
  have hmin : |s| - A ≤ min (k : ℤ) ((Fintype.card G : ℤ) - |s|) := by
    refine le_min ?_ ?_ <;> rcases abs_cases s with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> linarith
  unfold beta
  linarith

variable [DecidableEq G]

/-- The positivity step with a lower bound: `n₁ ∣ W` and `W > −n₁` give `a x = a (t x − g)`
(`General.exists_multiplier_of_dvd_W` with its bound `v − 2s + μ < n₁` replaced by `W > −n₁`). -/
theorem exists_multiplier_of_dvd_of_gt {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0)
    {n₁ m : ℤ} (hnm : n = n₁ * m) (hn₁ : 0 < n₁) (hm : 0 < m) {s : ℤ} (hs : ∑ x, a x = s)
    {t : ℕ} (htv : Nat.Coprime t (Fintype.card G))
    (hW : ∀ g, n₁ ∣ ∑ x, a x * a (t • x - g) - μ)
    (hlow : ∀ g, -n₁ < ∑ x, a x * a (t • x - g) - μ) :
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
  have e (g : G) : ∑ h, a (σ.symm (h + g)) * a h = ∑ x, a x * a (t • x - g) :=
    General.sum_symm_mul_eq a σ hσ g
  have hnw' (g : G) : ∃ c, w g = n₁ * c := by
    rw [hw]
    change n₁ ∣ ∑ h, a (σ.symm (h + g)) * a h - μ
    rw [e]
    exact hW g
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
  have hW' := ofFun_cross (R := ℤ) (fun x => a (σ.symm x)) a μ
  have hV := ofFun_cross (R := ℤ) a (fun x => a (σ.symm x)) μ
  simp only [Int.cast_id] at e1 e2 e3 e4 e5 e6 e7 hW' hV
  rw [← hw] at hW'
  have hwneg : (fun g => ∑ h, a (h + g) * a (σ.symm h) - μ) = fun g => w (-g) := by
    funext g
    rw [hw]
    simp only [sub_left_inj]
    exact Fintype.sum_equiv (Equiv.addRight g) _ _ (fun h => by simp [mul_comm])
  rw [hwneg] at hV
  have e7' : univSum ℤ G * univSum ℤ G =
      ((Fintype.card G : ℤ) : ℤ[G]) * univSum ℤ G := e7
  have hww : ofFun w * ofFun (fun g => w (-g)) = (n : ℤ[G]) ^ 2 := by
    rw [hW', hV]
    linear_combination
      (ofFun a * ofFun fun x => a (-x)) * e1 + ((n : ℤ[G]) + (μ : ℤ[G]) * univSum ℤ G) * e2 -
      (μ : ℤ[G]) * (ofFun fun x => a (-x)) * e3 - (μ : ℤ[G]) * (s : ℤ[G]) * e4 -
      (μ : ℤ[G]) * (ofFun fun x => a (σ.symm (-x))) * e6 - (μ : ℤ[G]) * (s : ℤ[G]) * e5 +
      2 * (μ : ℤ[G]) ^ 2 * e7' - 2 * (μ : ℤ[G]) * univSum ℤ G * e8
  have hwT : ofFun w * univSum ℤ G = (n : ℤ[G]) * univSum ℤ G := by
    rw [hW']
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
    have h1 : -n₁ < w y := by rw [hw]; dsimp only; rw [e]; exact hlow y
    rw [hu y] at h1
    by_contra hlt
    have h3 : n₁ * u y ≤ n₁ * (-1) := mul_le_mul_of_nonneg_left (by omega) hn₁.le
    linarith
  obtain ⟨g, hg⟩ := hpt u hu_ac hu_sum hu_ge
  have hfin : ofFun w * ofFun a = (n : ℤ[G]) * ofFun fun x => a (σ.symm x) := by
    rw [hW']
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
/-- Remark johnsonA, the point-mass lemma with `β`: `n = k − λ = n₁ m`, `t` prime to `v`,
`n₁ > 0` divides every coefficient `W(g) = ∑ₓ D x D (t x − g) − λ` of `D^(t) D^(−1) − λ G`, and
`n₁ > β = λ + min(k, v − |s|) − |s|`. Then `D^(t) = [g] D` with `g ∈ (t − 1) G`, and a translate
of `D` is fixed by `x ↦ t x`. -/
theorem pointmass_beta (hD : IsSDS k lam D) {n₁ m : ℤ} (hnm : (k : ℤ) - lam = n₁ * m)
    (hn₁ : 0 < n₁) {t : ℕ} (htv : Nat.Coprime t (Fintype.card G))
    (hW : ∀ g, n₁ ∣ ∑ x, (D x : ℤ) * D (t • x - g) - lam)
    (hβ : beta (Fintype.card G) k lam (∑ x, (D x : ℤ)) < n₁) :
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
  have hm : 0 < m := by
    rcases lt_or_ge 0 m with h | h
    · exact h
    · nlinarith
  have hn0 : (k : ℤ) - lam ≠ 0 := hn.ne'
  have hbij : Function.Bijective fun x : G => t • x :=
    Finite.injective_iff_bijective.1 (by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 htv))
  have hlow (g : G) : -n₁ < ∑ x, a x * a (t • x - g) - lam := by
    have hb : Function.Bijective fun x : G => t • x - g :=
      (Equiv.subRight g).bijective.comp hbij
    have := neg_beta_le D (lam := lam) hD.sum_abs hb
    linarith
  obtain ⟨g, hg⟩ := exists_multiplier_of_dvd_of_gt (a := a) ha hn0 hnm hn₁ hm rfl htv hW hlow
  obtain ⟨c₀, hc₀⟩ := Defect.exists_translate_fixed_of_shift (a := a) ha hn0 htv hg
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

end Beta

/-! ### Two facts on weak uniformizers -/

section PiAdicExtra

variable {A : Type*} [CommRing A] {π : A} (h : PiAdic π)
include h

/-- `π^m ∣ x y` with `π ∤ x` gives `π^m ∣ y`. -/
theorem piAdic_pow_dvd_of_mul {m : ℕ} {x y : A} (hx : ¬ π ∣ x) (hd : π ^ m ∣ x * y) :
    π ^ m ∣ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact dvd_zero _
  obtain ⟨b, y₀, rfl, hy₀⟩ := h.exists_split hy
  have hb : m ≤ b := h.le_of_pow_dvd (fun hd' => (h.prime x y₀ hd').elim hx hy₀)
    (by rw [show π ^ b * (x * y₀) = x * (π ^ b * y₀) by ring]; exact hd)
  exact dvd_mul_of_dvd_left (pow_dvd_pow π hb) _

/-- An exchange `τ x = y`, `τ y = x` with `π ∣ τ π` and `x y = π^N w`, `w` a unit, splits the
order evenly: `x = π^r x₀` with `π ∤ x₀` and `2 r = N`. -/
theorem piAdic_half (τ : A →+* A) (hτ : π ∣ τ π) {x y w : A} {N : ℕ} (hw : IsUnit w)
    (hxy : x * y = π ^ N * w) (hx : τ x = y) (hy : τ y = x) :
    ∃ r x₀, x = π ^ r * x₀ ∧ ¬ π ∣ x₀ ∧ 2 * r = N := by
  have hw1 : ¬ π ∣ w := fun hd => h.not_dvd_one (dvd_trans hd (isUnit_iff_dvd_one.1 hw))
  have hn0 : π ^ N * w ≠ 0 := by
    intro h0
    exact hw1 (by rw [h.pow_reg N h0]; exact dvd_zero π)
  have hx0 : x ≠ 0 := by rintro rfl; rw [zero_mul] at hxy; exact hn0 hxy.symm
  have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hxy; exact hn0 hxy.symm
  obtain ⟨a, x₀, hxa, hx₀⟩ := h.exists_split hx0
  obtain ⟨b, y₀, hyb, hy₀⟩ := h.exists_split hy0
  have hmap (r : ℕ) {z : A} (hz : π ^ r ∣ z) : π ^ r ∣ τ z := by
    obtain ⟨e, rfl⟩ := hz
    rw [map_mul, map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hτ r) _
  have hab : a ≤ b := h.le_of_pow_dvd hy₀ (by
    rw [← hyb, ← hx]; exact hmap a (by rw [hxa]; exact dvd_mul_right _ _))
  have hba : b ≤ a := h.le_of_pow_dvd hx₀ (by
    rw [← hxa, ← hy]; exact hmap b (by rw [hyb]; exact dvd_mul_right _ _))
  have hnot : ¬ π ∣ x₀ * y₀ := fun hd => (h.prime x₀ y₀ hd).elim hx₀ hy₀
  have key : π ^ (a + b) * (x₀ * y₀) = π ^ N * w := by rw [← hxy, hxa, hyb, pow_add]; ring
  have e1 : a + b = N := le_antisymm (h.le_of_pow_dvd hw1 ⟨x₀ * y₀, key.symm⟩)
    (h.le_of_pow_dvd hnot ⟨w, key⟩)
  exact ⟨a, x₀, hxa, hx₀, by omega⟩

/-- If `x y = π^N w` (`w` a unit), `x = π^r x₀` with `π ∤ x₀` and `x' = π^r x₁`, then
`π^N w ∣ x' y`. -/
theorem piAdic_dvd_of_split {x y x' x₀ x₁ w : A} {N r : ℕ} (hw : IsUnit w)
    (hxy : x * y = π ^ N * w) (hx : x = π ^ r * x₀) (hx₀ : ¬ π ∣ x₀) (hx' : x' = π ^ r * x₁)
    (hrN : r ≤ N) : π ^ N * w ∣ x' * y := by
  have h1 : π ^ r * (x₀ * y) = π ^ r * (π ^ (N - r) * w) := by
    rw [← mul_assoc, ← hx, hxy, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hrN]
  have h2 := h.pow_cancel r h1
  obtain ⟨y', hy'⟩ := piAdic_pow_dvd_of_mul h hx₀ (m := N - r) ⟨w, h2⟩
  refine ⟨((hw.unit⁻¹ : Aˣ) : A) * (x₁ * y'), ?_⟩
  have hwu : w * ((hw.unit⁻¹ : Aˣ) : A) = 1 := hw.mul_val_inv
  rw [hx', hy']
  have hp : π ^ N = π ^ r * π ^ (N - r) := by rw [← pow_add, Nat.add_sub_cancel' hrN]
  have : π ^ r * x₁ * (π ^ (N - r) * y') = π ^ N * (x₁ * y') := by rw [hp]; ring
  rw [this]
  linear_combination (-(π ^ N * (x₁ * y'))) * hwu

end PiAdicExtra

/-! ### The ring `𝔸 = 𝕎 k [X] / Φ_(q^(b+1))` -/

section Ring

variable (q b : ℕ) [hq : Fact q.Prime] (k : Type*) [Field k] [CharP k q]

/-- `𝕎 k [X] / Φ_(q^(b+1))`. -/
abbrev Cyc : Type _ := AdjoinRoot (cyclotomic (q ^ (b + 1)) (WittVector q k))

/-- The root `ζ` of `Φ_(q^(b+1))`. -/
noncomputable abbrev zeta : Cyc q b k := AdjoinRoot.root _

variable {q b k}

omit [CharP k q] in
theorem monic_cyc : (cyclotomic (q ^ (b + 1)) (WittVector q k)).Monic := cyclotomic.monic _ _

/-- `𝔸 → k`, `ζ ↦ 1`. -/
noncomputable def ev : Cyc q b k →+* k :=
  AdjoinRoot.lift WittVector.constantCoeff 1 (by
    rw [eval₂_eq_eval_map, map_cyclotomic, eval_one_cyclotomic_prime_pow, CharP.cast_eq_zero])

theorem ev_zeta : ev (zeta q b k) = 1 := AdjoinRoot.lift_root _

theorem ev_of (r : WittVector q k) : ev (AdjoinRoot.of _ r : Cyc q b k) = r.coeff 0 :=
  AdjoinRoot.lift_of _

omit [CharP k q] in
theorem sum_zeta_pow : ∑ l ∈ Finset.range q, (zeta q b k ^ q ^ b) ^ l = 0 := by
  have e := congrArg (fun p => p.eval₂ (AdjoinRoot.of (cyclotomic (q ^ (b + 1))
    (WittVector q k))) (zeta q b k)) (cyclotomic_prime_pow_eq_geom_sum (R := WittVector q k)
      (n := b) hq.out)
  simpa [eval₂_finsetSum, eval₂_pow, eval₂_X] using e.symm.trans (AdjoinRoot.eval₂_root _)

omit [CharP k q] in
theorem zeta_pow : zeta q b k ^ q ^ (b + 1) = 1 := by
  have h := geom_sum_mul (zeta q b k ^ q ^ b) q
  rw [sum_zeta_pow, zero_mul, ← pow_mul, ← pow_succ] at h
  exact (sub_eq_zero.1 h.symm)

omit [CharP k q] in
/-- `q = (ζ − 1)^φ y` and `(ζ − 1)^φ = q z`, `φ = (q − 1) q^b` (`General.cyclo_cert`). -/
theorem cert : ∃ y z : Cyc q b k, (q : Cyc q b k) = (zeta q b k - 1) ^ ((q - 1) * q ^ b) * y ∧
    (zeta q b k - 1) ^ ((q - 1) * q ^ b) = q * z :=
  General.cyclo_cert hq.out b _ _ sum_zeta_pow

omit [CharP k q] in
theorem sub_one_dvd_q : zeta q b k - 1 ∣ (q : Cyc q b k) := by
  obtain ⟨y, -, hy, -⟩ := cert (q := q) (b := b) (k := k)
  rw [hy]
  have h1 : 0 < (q - 1) * q ^ b := Nat.mul_pos (by have := hq.out.two_le; omega)
    (pow_pos hq.out.pos b)
  exact dvd_mul_of_dvd_left (dvd_pow_self _ h1.ne') _

theorem ev_sub_one : ev (zeta q b k - 1) = 0 := by rw [map_sub, ev_zeta, map_one, sub_self]

/-- `ev x = 0` gives `ζ − 1 ∣ x`. -/
theorem dvd_of_ev_eq_zero [PerfectRing k q] {x : Cyc q b k} (hx : ev x = 0) :
    zeta q b k - 1 ∣ x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨h1, hh⟩ : X - C 1 ∣ p - C (p.eval 1) := X_sub_C_dvd_sub_C_eval
  have hmk := congrArg (AdjoinRoot.mk (cyclotomic (q ^ (b + 1)) (WittVector q k))) hh
  rw [map_sub, map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, map_one]
    at hmk
  have hx' : ev (AdjoinRoot.of _ (p.eval 1) : Cyc q b k) = 0 := by
    rw [← hx, sub_eq_iff_eq_add.1 hmk, map_add, map_mul, ev_sub_one, zero_mul, zero_add]
  rw [ev_of] at hx'
  obtain ⟨c, hc⟩ := RM.witt_dvd_of_coeff_zero hx'
  rw [sub_eq_iff_eq_add.1 hmk, hc, map_mul, map_natCast]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left sub_one_dvd_q _)

/-- `q x = 0` gives `x = 0`. -/
theorem eq_zero_of_q_mul {x : Cyc q b k} (hx : (q : Cyc q b k) * x = 0) : x = 0 := by
  let pb := AdjoinRoot.powerBasis' (monic_cyc (q := q) (b := b) (k := k))
  apply pb.basis.repr.injective
  refine Finsupp.ext fun i => ?_
  have h2 : (q : WittVector q k) • x = 0 := by rw [Algebra.smul_def, map_natCast]; exact hx
  have := congrArg (fun z => pb.basis.repr z i) h2
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at this
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 this).resolve_left (WittVector.p_nonzero q k)

omit [CharP k q] in
/-- `q^m ∣ x` gives `q^m ∣` every coordinate of `x`. -/
theorem coord_dvd {x : Cyc q b k} {m : ℕ} (h : (q : Cyc q b k) ^ m ∣ x)
    (i : Fin (AdjoinRoot.powerBasis' (monic_cyc (q := q) (b := b) (k := k))).dim) :
    (q : WittVector q k) ^ m ∣
      (AdjoinRoot.powerBasis' (monic_cyc (q := q) (b := b) (k := k))).basis.repr x i := by
  obtain ⟨y, rfl⟩ := h
  have e : (q : Cyc q b k) ^ m * y = ((q : WittVector q k) ^ m) • y := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [e, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

theorem piAdic [PerfectRing k q] : PiAdic (zeta q b k - 1) where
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
    obtain ⟨c, hc⟩ := sub_one_dvd_q (q := q) (b := b) (k := k)
    exact eq_zero_of_q_mul (by rw [hc, mul_comm _ c, mul_assoc, hx, mul_zero])
  sep x hx := by
    by_contra hall
    push Not at hall
    apply hx
    let pb := AdjoinRoot.powerBasis' (monic_cyc (q := q) (b := b) (k := k))
    apply pb.basis.repr.injective
    refine Finsupp.ext fun i => ?_
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    refine RM.witt_eq_zero_of_forall fun m => coord_dvd ?_ i
    obtain ⟨-, z, -, hz⟩ := cert (q := q) (b := b) (k := k)
    refine dvd_trans ?_ (hall ((q - 1) * q ^ b * m))
    rw [pow_mul, hz, mul_pow]
    exact dvd_mul_right _ _

theorem nontrivial : Nontrivial (Cyc q b k) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg ev h
    rw [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩

theorem isDomain [PerfectRing k q] : IsDomain (Cyc q b k) :=
  have := nontrivial (q := q) (b := b) (k := k)
  piAdic.isDomain

theorem isPrimitiveRoot_zeta [PerfectRing k q] :
    IsPrimitiveRoot (zeta q b k) (q ^ (b + 1)) := by
  have := nontrivial (q := q) (b := b) (k := k)
  refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (fun h1 => ?_) zeta_pow)
  have h := sum_zeta_pow (q := q) (b := b) (k := k)
  rw [h1] at h
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  exact one_ne_zero (eq_zero_of_q_mul (by rw [h, zero_mul]))

/-- `q = (ζ − 1)^φ u` with `u` a unit. -/
theorem q_eq_pow_mul_unit [PerfectRing k q] :
    ∃ u : Cyc q b k, IsUnit u ∧ (q : Cyc q b k) = (zeta q b k - 1) ^ ((q - 1) * q ^ b) * u := by
  have := isDomain (q := q) (b := b) (k := k)
  obtain ⟨y, z, hy, hz⟩ := cert (q := q) (b := b) (k := k)
  have hq0 : (q : Cyc q b k) ≠ 0 := fun h0 =>
    one_ne_zero (eq_zero_of_q_mul (x := (1 : Cyc q b k)) (by rw [h0, zero_mul]))
  have hzy : z * y = 1 := by
    have : (q : Cyc q b k) * 1 = q * (z * y) := by rw [mul_one]; nth_rw 1 [hy]; rw [hz]; ring
    exact (mul_left_cancel₀ hq0 this).symm
  exact ⟨y, isUnit_iff_exists_inv.2 ⟨z, by rw [mul_comm, hzy]⟩, hy⟩

end Ring


/-! ### The divisibility step at one prime -/

section Divisibility

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
theorem chiVal_pow {R : Type*} [CommRing R] (χ : Multiplicative G →* Rˣ) (m : ℕ) (x : G) :
    Witt.chiVal (χ ^ m) x = Witt.chiVal χ (m • x) := by
  simp [Witt.chiVal]

omit [Fintype G] [DecidableEq G] in
theorem chi_eq_one_of_chiVal {R : Type*} [CommRing R] {χ : Multiplicative G →* Rˣ}
    (h : ∀ x, Witt.chiVal χ x = 1) : χ = 1 := by
  refine MonoidHom.ext fun m => Units.ext ?_
  have := h (Multiplicative.toAdd m)
  rw [Witt.chiVal, ofAdd_toAdd] at this
  rw [this, MonoidHom.one_apply, Units.val_one]

open _root_.SignedDifferenceSets.Witt in
/-- The divisibility step at one prime `q`, in `𝔸 = 𝕎 k [X] / Φ_(q^(b+1))` with a primitive
`e'`-th root of unity `ξ ∈ k`. -/
theorem pow_dvd_cross_of_field {q : ℕ} [hq : Fact q.Prime] {k : Type*} [Field k] [CharP k q]
    [PerfectRing k q] {e' : ℕ} [NeZero e'] {ξ : k} (hξ : IsPrimitiveRoot ξ e')
    {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) {E w v' b f t : ℕ}
    {n' : ℤ} (hn : n = (q : ℤ) ^ E * n') (hn' : ¬ (q : ℤ) ∣ n')
    (hv : Fintype.card G = q ^ w * v') (hqv : ¬ q ∣ v')
    (he : AddMonoid.exponent G ∣ q ^ (b + 1) * e') (hqe : ¬ q ∣ e')
    (htv : Nat.Coprime t (Fintype.card G))
    (hgood : t % e' = q ^ f % e' ∨ (q ^ f + 1) % e' = 0) (g : G) :
    (q : ℤ) ^ (E - w) ∣ ∑ x, a x * a (t • x - g) - μ := by
  have hqp := hq.out
  have := isDomain (q := q) (b := b) (k := k)
  have hζ := isPrimitiveRoot_zeta (q := q) (b := b) (k := k)
  have hcop : Nat.Coprime (q ^ (b + 1)) e' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqe)
  have hinj : Function.Injective
      (AdjoinRoot.of (cyclotomic (q ^ (b + 1)) (WittVector q k))) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by
      rw [degree_cyclotomic]
      exact_mod_cast (Nat.totient_pos.2 (pow_pos hqp.pos _)).ne')
  have hτW : IsPrimitiveRoot (WittVector.teichmuller q ξ) e' :=
    hξ.map_of_injective teichmuller_injective
  obtain ⟨τ, hτdef⟩ : ∃ τ : Cyc q b k, τ = AdjoinRoot.of _ (WittVector.teichmuller q ξ) :=
    ⟨_, rfl⟩
  have hτ : IsPrimitiveRoot τ e' := hτdef ▸ hτW.map_of_injective hinj
  set N := q ^ (b + 1) * e' with hN
  have hρ : IsPrimitiveRoot (zeta q b k * τ) N := by
    rw [IsPrimitiveRoot.iff_orderOf, (Commute.all _ τ).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hζ.eq_orderOf, ← hτ.eq_orderOf]; exact hcop), ← hζ.eq_orderOf,
      ← hτ.eq_orderOf]
  have hN0 : NeZero N := ⟨mul_ne_zero (pow_ne_zero _ hqp.ne_zero) (NeZero.ne e')⟩
  have : HasEnoughRootsOfUnity (Cyc q b k) N := ⟨⟨_, hρ⟩, rootsOfUnity.isCyclic _ _⟩
  have : HasEnoughRootsOfUnity (Cyc q b k) (Monoid.exponent (Multiplicative G)) :=
    HasEnoughRootsOfUnity.of_dvd _ (by simpa using he)
  have : Fintype (Multiplicative G →* (Cyc q b k)ˣ) := Fintype.ofFinite _
  have hexpx (m : ℕ) (hm : AddMonoid.exponent G ∣ m) (x : G) : m • x = 0 := by
    rw [AddMonoid.nsmul_eq_mod_exponent, Nat.mod_eq_zero_of_dvd hm, zero_nsmul]
  have hNx (x : G) : N • x = 0 := hexpx N he x
  -- the ring maps `σ_u`: Frobenius`^f` on `𝕎 k`, `ζ ↦ ζ^u`
  have hsig (u : ℕ) (hu : Nat.Coprime u q) (huf : u % e' = q ^ f % e') :
      ∃ σA : Cyc q b k →+* Cyc q b k,
        (∀ (χ : Multiplicative G →* (Cyc q b k)ˣ) x, σA (chiVal χ x) = chiVal χ (u • x)) ∧
          zeta q b k - 1 ∣ σA (zeta q b k - 1) := by
    let F : WittVector q k →+* WittVector q k :=
      (WittVector.frobenius : WittVector q k →+* _) ^ f
    let σA : Cyc q b k →+* Cyc q b k :=
      AdjoinRoot.lift ((AdjoinRoot.of _).comp F) (zeta q b k ^ u) (by
        rw [eval₂_eq_eval_map, map_cyclotomic]
        exact ((hζ.pow_of_coprime u (Nat.Coprime.pow_right _ hu)).isRoot_cyclotomic
          (pow_pos hqp.pos _)).eq_zero)
    have hσof (r : WittVector q k) : σA (AdjoinRoot.of _ r) = AdjoinRoot.of _ (F r) :=
      AdjoinRoot.lift_of _
    have hσζ : σA (zeta q b k) = zeta q b k ^ u := AdjoinRoot.lift_root _
    have hσρ : σA (zeta q b k * τ) = (zeta q b k * τ) ^ u := by
      rw [map_mul, hσζ, mul_pow, hτdef, hσof, frobenius_pow_apply hξ hτW.pow_eq_one f, map_pow,
        ← hτdef, ← pow_mod_orderOf τ (q ^ f), ← pow_mod_orderOf τ u, ← hτ.eq_orderOf, huf]
    refine ⟨σA, fun χ x => ?_, ?_⟩
    · have hx1 : chiVal χ x ^ N = 1 := by rw [← chiVal_nsmul, hNx, chiVal_zero]
      obtain ⟨i, -, hi⟩ := hρ.eq_pow_of_pow_eq_one hx1
      rw [chiVal_nsmul, ← hi, map_pow, hσρ, ← pow_mul, ← pow_mul, mul_comm u i]
    · rw [map_sub, map_one, hσζ]
      simpa using sub_dvd_pow_sub_pow (zeta q b k) 1 u
  -- `n = π^(φ E) w`, `w` a unit
  obtain ⟨uq, huq, hquq⟩ := q_eq_pow_mul_unit (q := q) (b := b) (k := k)
  have hn'u : IsUnit ((n' : ℤ) : Cyc q b k) := by
    have h1 : IsUnit ((n' : ℤ) : WittVector q k) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ (by
        have e : WittVector.constantCoeff ((n' : ℤ) : WittVector q k) = (n' : k) :=
          map_intCast _ _
        change WittVector.constantCoeff ((n' : ℤ) : WittVector q k) ≠ 0
        rw [e]
        exact fun h0 => hn' ((CharP.intCast_eq_zero_iff _ q n').1 h0))
    simpa using h1.map (AdjoinRoot.of (cyclotomic (q ^ (b + 1)) (WittVector q k)))
  set M := (q - 1) * q ^ b * E with hM
  have hnw : ((n : ℤ) : Cyc q b k) = (zeta q b k - 1) ^ M * (uq ^ E * (n' : Cyc q b k)) := by
    rw [hn, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hquq, hM, pow_mul]
    ring
  have hw : IsUnit (uq ^ E * (n' : Cyc q b k)) := (huq.pow E).mul hn'u
  have hπ := piAdic (q := q) (b := b) (k := k)
  -- `x ↦ t x`
  let σ := RM.smulEquiv G htv
  have hσ (x : G) : σ x = t • x := rfl
  -- the character sums `X χ = χ(a)`, `Y χ = χ(a^(−1))`
  let X : (Multiplicative G →* (Cyc q b k)ˣ) → Cyc q b k :=
    fun χ => ∑ x, ((a x : ℤ) : Cyc q b k) * chiVal χ x
  let Y : (Multiplicative G →* (Cyc q b k)ˣ) → Cyc q b k :=
    fun χ => ∑ x, ((a (-x) : ℤ) : Cyc q b k) * chiVal χ x
  have hXY (χ : Multiplicative G →* (Cyc q b k)ˣ) :
      X χ * Y χ = n + μ * ∑ x, chiVal χ x := by
    have e2 := congrArg (chiAlg χ)
      (ofFun_mul_ofFun_neg_of_autocorr (R := Cyc q b k) ha)
    simp only [map_mul, map_add, map_intCast, chiAlg_ofFun, chiAlg_univSum] at e2
    exact e2
  have hXt (χ : Multiplicative G →* (Cyc q b k)ˣ) :
      ∑ x, ((a (σ.symm x) : ℤ) : Cyc q b k) * chiVal χ x = X (χ ^ t) := by
    change _ = ∑ x, ((a x : ℤ) : Cyc q b k) * chiVal (χ ^ t) x
    refine Fintype.sum_equiv σ.symm.toEquiv _ _ fun x => ?_
    change _ = ((a (σ.symm x) : ℤ) : Cyc q b k) * chiVal (χ ^ t) (σ.symm x)
    rw [chiVal_pow, ← hσ, AddEquiv.apply_symm_apply]
  have hW (χ : Multiplicative G →* (Cyc q b k)ˣ) :
      ∑ y, ((∑ h, a (σ.symm (h + y)) * a h - μ : ℤ) : Cyc q b k) * chiVal χ y =
        X (χ ^ t) * Y χ - μ * ∑ x, chiVal χ x := by
    have e1 := congrArg (chiAlg χ)
      (ofFun_cross (R := Cyc q b k) (fun x => a (σ.symm x)) a μ)
    simp only [map_sub, map_mul, map_intCast, chiAlg_ofFun, chiAlg_univSum] at e1
    rw [e1, hXt]
  have hpow_ne (χ : Multiplicative G →* (Cyc q b k)ˣ) (hχ : χ ≠ 1) : χ ^ t ≠ 1 := by
    intro h1
    refine hχ (chi_eq_one_of_chiVal fun x => ?_)
    have := congrArg (fun ψ => chiVal ψ (σ.symm x)) h1
    simp only [chiVal_pow, chiVal_one] at this
    rwa [← hσ, AddEquiv.apply_symm_apply] at this
  -- every character value of `W` is divisible by `n`
  have hchar (χ : Multiplicative G →* (Cyc q b k)ˣ) :
      ((n : ℤ) : Cyc q b k) ∣
        ∑ y, ((∑ h, a (σ.symm (h + y)) * a h - μ : ℤ) : Cyc q b k) * chiVal χ y := by
    rw [hW]
    by_cases hχ : χ = 1
    · subst hχ
      rw [chi_eq_one_of_chiVal (χ := (1 : Multiplicative G →* (Cyc q b k)ˣ) ^ t) fun x => by
        rw [chiVal_pow, chiVal_one], hXY, add_sub_cancel_right]
    rw [sum_chiVal_eq_zero hχ, mul_zero, sub_zero]
    have hXY' (ψ : Multiplicative G →* (Cyc q b k)ˣ) (hψ : ψ ≠ 1) : X ψ * Y ψ = n := by
      rw [hXY, sum_chiVal_eq_zero hψ, mul_zero, add_zero]
    rcases hgood with htf | hf1
    · -- `t` is a power of `q` modulo `e'`
      set u := if q ∣ t then t + e' else t with hu
      have hut (x : G) : u • x = t • x := by
        rw [hu]
        split_ifs with hqt
        · have hqG : ¬ q ∣ Fintype.card G := fun hd =>
            hqp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hqt htv).eq_one_of_dvd hd)
          have hcq : Nat.Coprime (Fintype.card G) q :=
            Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqG)
          have hexpc : AddMonoid.exponent G ∣ Fintype.card G := by
            simpa using Group.exponent_dvd_card (G := Multiplicative G)
          have hexp : AddMonoid.exponent G ∣ e' :=
            (Nat.Coprime.pow_right (b + 1) (Nat.Coprime.coprime_dvd_left hexpc hcq)
              ).dvd_of_dvd_mul_left he
          rw [add_nsmul, hexpx e' hexp x, add_zero]
        · rfl
      have huq : Nat.Coprime u q := by
        rw [hu]
        split_ifs with hqt
        · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun hd =>
            hqe ((Nat.dvd_add_right hqt).1 hd))
        · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqt)
      have huf : u % e' = q ^ f % e' := by
        rw [hu]
        split_ifs
        · rw [Nat.add_mod_right, htf]
        · exact htf
      obtain ⟨σA, hσchi, hσπ⟩ := hsig u huq huf
      have hfrob : X (χ ^ t) = σA (X χ) := by
        simp only [X, map_sum, map_mul, map_intCast, hσchi, hut, chiVal_pow]
      rw [hfrob]
      refine hπ.dvd_map_mul σA hσπ hw hnw (hXY' χ hχ) ?_
      rw [← map_mul, hXY' χ hχ, map_intCast]
    · -- `−1` is a power of `q` modulo `e'`: `τ = σ_T` with `T = N − 1`
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
      set T := N - 1 with hT
      have hTq : Nat.Coprime T q := by
        refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun hd => ?_)
        have hqN : q ∣ T + 1 := by
          rw [hT, Nat.sub_add_cancel hN1]
          exact dvd_mul_of_dvd_left (dvd_pow_self q (Nat.succ_ne_zero b)) _
        exact hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right hd).1 hqN))
      have hTf : T % e' = q ^ f % e' := by
        have h1 : T + 1 ≡ q ^ f + 1 [MOD e'] := by
          rw [hT, Nat.sub_add_cancel hN1]
          exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left e' _)).trans
            (Nat.modEq_zero_iff_dvd.2 (Nat.dvd_of_mod_eq_zero hf1)).symm
        exact Nat.ModEq.add_right_cancel' 1 h1
      obtain ⟨τA, hτchi, hτπ⟩ := hsig T hTq hTf
      have hTx (x : G) : T • x = -x := by
        refine eq_neg_of_add_eq_zero_left ?_
        rw [← succ_nsmul, hT, Nat.sub_add_cancel hN1, hNx]
      have hτX (ψ : Multiplicative G →* (Cyc q b k)ˣ) : τA (X ψ) = Y ψ := by
        simp only [X, Y, map_sum, map_mul, map_intCast, hτchi, hTx]
        exact Fintype.sum_equiv (Equiv.neg G) _ _ fun x => by simp
      have hτY (ψ : Multiplicative G →* (Cyc q b k)ˣ) : τA (Y ψ) = X ψ := by
        simp only [X, Y, map_sum, map_mul, map_intCast, hτchi, hTx]
        exact Fintype.sum_equiv (Equiv.neg G) _ _ fun x => by simp
      have hsplit (ψ : Multiplicative G →* (Cyc q b k)ˣ) (hψ : ψ ≠ 1) :
          ∃ r x₀, X ψ = (zeta q b k - 1) ^ r * x₀ ∧ ¬ zeta q b k - 1 ∣ x₀ ∧ 2 * r = M :=
        piAdic_half hπ τA hτπ hw (by rw [hXY' ψ hψ, hnw]) (hτX ψ) (hτY ψ)
      obtain ⟨r, x₀, hx, hx₀, hr⟩ := hsplit χ hχ
      obtain ⟨r', x₁, hx', -, hr'⟩ := hsplit (χ ^ t) (hpow_ne χ hχ)
      obtain rfl : r' = r := by omega
      rw [hnw]
      exact piAdic_dvd_of_split hπ hw (by rw [hXY' χ hχ, hnw]) hx hx₀ hx' (by omega)
  -- Fourier inversion: `n ∣ |G| W(g)` in `𝔸`, then in `ℤ`
  have hinv := sum_dual_inversion (R := Cyc q b k)
    (fun y => ((∑ h, a (σ.symm (h + y)) * a h - μ : ℤ) : Cyc q b k)) g
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (Fintype.card G : ℤ) * (∑ h, a (σ.symm (h + g)) * a h - μ) :=
    ⟨_, rfl⟩
  have hdiv : ((n : ℤ) : Cyc q b k) ∣ ((z : ℤ) : Cyc q b k) := by
    rw [hz, Int.cast_mul, Int.cast_natCast, ← hinv]
    exact Finset.dvd_sum fun χ _ => (hchar χ).mul_right _
  have hqE : (q : Cyc q b k) ^ E ∣ ((z : ℤ) : Cyc q b k) :=
    dvd_trans ⟨(n' : Cyc q b k), by rw [hn]; push_cast; ring⟩ hdiv
  have hdim : 0 < (AdjoinRoot.powerBasis' (monic_cyc (q := q) (b := b) (k := k))).dim := by
    change 0 < (cyclotomic (q ^ (b + 1)) (WittVector q k)).natDegree
    rw [natDegree_cyclotomic]
    exact Nat.totient_pos.2 (pow_pos hqp.pos _)
  have hrep : (AdjoinRoot.powerBasis' (monic_cyc (q := q) (b := b) (k := k))).basis.repr
      ((z : ℤ) : Cyc q b k) ⟨0, hdim⟩ = (z : WittVector q k) := by
    have e : ((z : ℤ) : Cyc q b k) = (z : WittVector q k) •
        (AdjoinRoot.powerBasis' (monic_cyc (q := q) (b := b) (k := k))).basis ⟨0, hdim⟩ := by
      rw [PowerBasis.basis_eq_pow, Fin.val_mk, pow_zero, Algebra.smul_def, mul_one, map_intCast]
    rw [e, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have hWq := coord_dvd hqE ⟨0, hdim⟩
  rw [hrep] at hWq
  have hZ := prime_pow_dvd_of_dvd_intCast hWq
  rw [hz, hv, Nat.cast_mul, mul_assoc, General.sum_symm_mul_eq a σ hσ g] at hZ
  rcases le_or_gt E w with hEw | hEw
  · rw [Nat.sub_eq_zero_of_le hEw, pow_zero]
    exact one_dvd _
  · have hsplitE : (q : ℤ) ^ E = (q : ℤ) ^ w * (q : ℤ) ^ (E - w) := by
      rw [← pow_add, Nat.add_sub_cancel' hEw.le]
    rw [hsplitE, Nat.cast_pow] at hZ
    have h2 := (mul_dvd_mul_iff_left (pow_ne_zero w (by exact_mod_cast hqp.ne_zero :
      (q : ℤ) ≠ 0))).1 hZ
    exact ((Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hqp).2 hqv)).pow_left
      ).dvd_of_dvd_mul_left h2

end Divisibility

/-! ### Theorem A, clause (a) -/

section TheoremA

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `q` is `t`-good for the exponent `e`: `t` or `−1` is a power of `q` modulo the part
`ordCompl[q] e` of `e` prime to `q`. -/
def IsGood (e q : ℕ) (t : ℤ) : Prop :=
  ∃ f : ℕ, (t : ZMod (ordCompl[q] e)) = (q : ZMod (ordCompl[q] e)) ^ f ∨
    (-1 : ZMod (ordCompl[q] e)) = (q : ZMod (ordCompl[q] e)) ^ f

/-- Johnson's modulus `M_t`: the product of `q^max(0, v_q(n) − v_q(v))` over the `t`-good primes
`q ∣ n`, for the exponent `e` of the group. -/
noncomputable def johnsonM (v e n : ℕ) (t : ℤ) : ℕ := by
  classical
  exact ∏ q ∈ n.primeFactors.filter (fun q => IsGood e q t),
    q ^ (n.factorization q - v.factorization q)

/-- The divisibility step at a `t`-good prime `q ∣ n`: `q^max(0, v_q(n) − v_q(v))` divides every
coefficient of `a^(t) a^(−1) − μ G`. -/
theorem pow_dvd_W_of_isGood {a : G → ℤ} {n : ℕ} {μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) {q t : ℕ}
    (hq : q.Prime) (hn : n ≠ 0) (htv : Nat.Coprime t (Fintype.card G))
    (hgood : IsGood (AddMonoid.exponent G) q t) (g : G) :
    (q : ℤ) ^ (n.factorization q - (Fintype.card G).factorization q) ∣
      ∑ x, a x * a (t • x - g) - μ := by
  have : Fact q.Prime := ⟨hq⟩
  have hexp0 : AddMonoid.exponent G ≠ 0 := AddMonoid.exponent_ne_zero_of_finite
  set e' := ordCompl[q] (AddMonoid.exponent G) with he'
  have he'0 : e' ≠ 0 := (Nat.ordCompl_pos q hexp0).ne'
  have hqe : ¬ q ∣ e' := Nat.not_dvd_ordCompl hq hexp0
  have he : AddMonoid.exponent G ∣ q ^ ((AddMonoid.exponent G).factorization q + 1) * e' := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self (AddMonoid.exponent G) q]
    exact mul_dvd_mul_right (pow_dvd_pow q (Nat.le_succ _)) _
  have hn' : ¬ (q : ℤ) ∣ ((ordCompl[q] n : ℕ) : ℤ) := by
    exact_mod_cast Nat.not_dvd_ordCompl hq hn
  have hnq : ((n : ℕ) : ℤ) = (q : ℤ) ^ (n.factorization q) * ((ordCompl[q] n : ℕ) : ℤ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have hv := (Nat.ordProj_mul_ordCompl_eq_self (Fintype.card G) q).symm
  have hqv := Nat.not_dvd_ordCompl hq (Fintype.card_ne_zero (α := G))
  obtain ⟨f, hf⟩ := hgood
  have hgood' : t % e' = q ^ f % e' ∨ (q ^ f + 1) % e' = 0 := by
    rcases hf with h | h
    · left
      exact (ZMod.natCast_eq_natCast_iff' t (q ^ f) e').1 (by push_cast; exact_mod_cast h)
    · right
      refine Nat.mod_eq_zero_of_dvd ((CharP.cast_eq_zero_iff (ZMod e') e' (q ^ f + 1)).1 ?_)
      push_cast
      rw [← h]
      ring
  have : NeZero e' := ⟨he'0⟩
  have hF : Nat.totient e' ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero he'0)).ne'
  have hcop : Nat.Coprime q e' := (Nat.Prime.coprime_iff_not_dvd hq).2 hqe
  have hdvd : e' ∣ Nat.card (GaloisField q (Nat.totient e')) - 1 := by
    rw [GaloisField.card q _ hF]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).1 (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨ξ, hξ⟩ := Witt.exists_isPrimitiveRoot_of_dvd hdvd
  exact pow_dvd_cross_of_field (k := GaloisField q (Nat.totient e')) hξ ha hnq hn' hv hqv he hqe
    htv hgood' g

omit [DecidableEq G] in
/-- The prime powers of `johnsonM` are pairwise coprime. -/
theorem pairwise_coprime_johnsonM (v n : ℕ) (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    (s : Set ℕ).Pairwise (Function.onFun IsCoprime
      fun q : ℕ => (q : ℤ) ^ (n.factorization q - v.factorization q)) := by
  intro q hq r hr hqr
  have hq' := Nat.prime_of_mem_primeFactors (hs hq)
  have hr' := Nat.prime_of_mem_primeFactors (hs hr)
  exact IsCoprime.pow (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq' hr').2 hqr))

omit [Fintype G] [DecidableEq G] in
/-- `M_t ∣ n`. -/
theorem johnsonM_dvd (v e n : ℕ) (t : ℤ) : johnsonM v e n t ∣ n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  rw [← Int.natCast_dvd_natCast]
  unfold johnsonM
  push_cast
  refine Finset.prod_dvd_of_coprime
    (pairwise_coprime_johnsonM v n _ (Finset.filter_subset _ _)) fun q hq => ?_
  have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1
  exact_mod_cast (pow_dvd_pow q (Nat.sub_le _ _)).trans (Nat.ordProj_dvd n q)

omit [Fintype G] [DecidableEq G] in
/-- Each `t`-good prime `q ∣ n` contributes `q^max(0, v_q(n) − v_q(v))` to `M_t`. -/
theorem pow_dvd_johnsonM {v e n q : ℕ} {t : ℤ} (hq : q.Prime) (hqn : q ∣ n) (hn : n ≠ 0)
    (hg : IsGood e q t) : q ^ (n.factorization q - v.factorization q) ∣ johnsonM v e n t := by
  classical
  unfold johnsonM
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hq, hqn, hn⟩, hg⟩)

omit [Fintype G] [DecidableEq G] in
theorem johnsonM_pos (v e n : ℕ) (t : ℤ) : 0 < johnsonM v e n t := by
  classical
  unfold johnsonM
  exact Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).pos _

/-- The divisibility step of Gordon and Schmidt: `M_t` divides every coefficient of
`a^(t) a^(−1) − μ G`. -/
theorem johnsonM_dvd_W {a : G → ℤ} {n : ℕ} {μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then (n : ℤ) else 0) + μ) (hn : n ≠ 0) {t : ℕ}
    (htv : Nat.Coprime t (Fintype.card G)) (g : G) :
    (johnsonM (Fintype.card G) (AddMonoid.exponent G) n t : ℤ) ∣
      ∑ x, a x * a (t • x - g) - μ := by
  classical
  unfold johnsonM
  push_cast
  refine Finset.prod_dvd_of_coprime
    (pairwise_coprime_johnsonM _ n _ (Finset.filter_subset _ _)) fun q hq => ?_
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
  exact pow_dvd_W_of_isGood ha (Nat.prime_of_mem_primeFactors hq1) hn htv hq2 g

variable {k : ℕ} {lam : ℤ} {D : G → SignType}

omit [DecidableEq G] in
/-- **Theorem A (a)** (Johnson; the signed form of Gordon and Schmidt's Theorem 3.1 with `λ`
replaced by `β`): for an SDS `D` and `t` prime to `v`, if `M_t > β = λ + min(k, v − |s|) − |s|`,
then `t` is a multiplier, `D^(t) = [g] D` (`D x = D (t x − g)`) with `g ∈ (t − 1) G`, and a
translate of `D` is fixed by `x ↦ t x`. -/
theorem IsSDS.exists_fixed_of_johnsonM (hD : IsSDS k lam D) {t : ℕ}
    (htv : Nat.Coprime t (Fintype.card G))
    (hM : beta (Fintype.card G) k lam (∑ x, (D x : ℤ)) <
      johnsonM (Fintype.card G) (AddMonoid.exponent G) ((k : ℤ) - lam).toNat t) :
    (∃ g : G, (∃ x₀ : G, g = t • x₀ - x₀) ∧ ∀ x, D x = D (t • x - g)) ∧
      ∃ c : G, ∀ x, D (t • x + c) = D (x + c) := by
  classical
  set n := ((k : ℤ) - lam).toNat with hn
  set M := johnsonM (Fintype.card G) (AddMonoid.exponent G) n t
  rcases eq_or_ne n 0 with hn0 | hn0
  · have hM1 : M = 1 := by
      simp only [M, johnsonM, hn0, Nat.primeFactors_zero, Finset.filter_empty, Finset.prod_empty]
    rw [hM1] at hM
    exact pointmass_beta hD (n₁ := 1) (m := (k : ℤ) - lam) (by ring) one_pos htv
      (fun _ => one_dvd _) (by exact_mod_cast hM)
  · have hnk : (n : ℤ) = (k : ℤ) - lam := Int.toNat_of_nonneg (by omega)
    obtain ⟨m, hm⟩ := johnsonM_dvd (Fintype.card G) (AddMonoid.exponent G) n t
    refine pointmass_beta hD (n₁ := M) (m := m) (by rw [← hnk]; exact_mod_cast hm)
      (by exact_mod_cast johnsonM_pos _ _ _ _) htv (fun g => ?_) hM
    have ha := hD.autocorr
    rw [← hnk] at ha
    exact johnsonM_dvd_W ha hn0 htv g

end TheoremA

/-! ### Rows: Theorem A's divisibility, `β`, and the orbit exhaust -/

section Rows

/-- The divisibility step at one prime on a row `Grp ms`, with checkable hypotheses:
`n = q^E n'`, `v = q^w v'` (`q ∤ n'`, `q ∤ v'`), `q^(b+1) e'` a multiple of every factor
(so of the exponent) with `q ∤ e'`, and `t` or `−1` a power `q^f` modulo `e'`. -/
theorem pow_dvd_W_row {ms : List ℕ} [Fintype (Grp ms)]
    {a : Grp ms → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) {q E w v' b e' f t : ℕ}
    (hq : q.Prime) {n' : ℤ} (hn : n = (q : ℤ) ^ E * n') (hn' : n' % q ≠ 0)
    (hv : ms.prod = q ^ w * v') (hqv : v' % q ≠ 0) (he : ∀ m ∈ ms, q ^ (b + 1) * e' % m = 0)
    (hqe : e' % q ≠ 0) (htv : Nat.Coprime t ms.prod)
    (hgood : t % e' = q ^ f % e' ∨ (q ^ f + 1) % e' = 0) (g : Grp ms) :
    (q : ℤ) ^ (E - w) ∣ ∑ x, a x * a (t • x - g) - μ := by
  have : Fact q.Prime := ⟨hq⟩
  have hcard : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have he0 : e' ≠ 0 := by rintro rfl; exact hqe (Nat.zero_mod q)
  have : NeZero e' := ⟨he0⟩
  have hex : AddMonoid.exponent (Grp ms) ∣ q ^ (b + 1) * e' :=
    AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
      rw [Grp.nsmul_eq_of_mod ms (b := 0) (fun m hm => by rw [he m hm, Nat.zero_mod]) x,
        zero_nsmul]
  have hcop : Nat.Coprime q e' := (Nat.Prime.coprime_iff_not_dvd hq).2 fun h =>
    hqe (Nat.mod_eq_zero_of_dvd h)
  have hF : Nat.totient e' ≠ 0 := (Nat.totient_pos.2 (Nat.pos_of_ne_zero he0)).ne'
  have hdvd : e' ∣ Nat.card (GaloisField q (Nat.totient e')) - 1 := by
    rw [GaloisField.card q _ hF]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq.pos)).1 (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨ξ, hξ⟩ := Witt.exists_isPrimitiveRoot_of_dvd hdvd
  exact pow_dvd_cross_of_field (k := GaloisField q (Nat.totient e')) hξ ha hn
    (fun h => hn' (Int.emod_eq_zero_of_dvd h))
    (by rw [hcard]; exact hv) (fun h => hqv (Nat.mod_eq_zero_of_dvd h)) hex
    (fun h => hqe (Nat.mod_eq_zero_of_dvd h)) (by rw [hcard]; exact htv) hgood g

/-- A row `Grp ms`, `(k, λ)` has no SDS if `n = n₁ m` with `n₁ > β` dividing the coefficients
of `a^(t) a^(−1) − λ G` for every `a` with the autocorrelation of an SDS (Theorem A's
divisibility), `s² = k + λ (v − 1)` and the orbit exhaust of `x ↦ t x` for `s` holds:
`pointmass_beta` fixes a translate, whose sign sum is `±s`. -/
theorem not_hasSDS_of_dvd_W {ms : List ℕ} {k : ℕ} {lam : ℤ} {t : ℕ} {s : ℤ} {n₁ m : ℤ}
    (inst : Fintype (Grp ms)) (hnm : (k : ℤ) - lam = n₁ * m) (hn₁ : 0 < n₁)
    (htv : Nat.Coprime t ms.prod)
    (hss : s * s = k + lam * ((ms.prod : ℤ) - 1)) (hβ : beta ms.prod k lam s < n₁)
    (hdiv : ∀ a : Grp ms → ℤ,
      (∀ g, ∑ h, a h * a (h + g) = (if g = 0 then (k : ℤ) - lam else 0) + lam) →
        ∀ g, n₁ ∣ ∑ x, a x * a (t • x - g) - lam)
    (hex : orbitExhaust ms k lam t s = true) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  have hcard : Fintype.card (Grp ms) = ms.prod := Grp.card_eq ms
  have hsum := hD.sum_sq
  rw [hcard] at hsum
  have hs2 : (∑ x, (D x : ℤ)) * (∑ x, (D x : ℤ)) = s * s := by rw [← sq, hsum, hss]
  have habs : |∑ x, (D x : ℤ)| = |s| := by
    rcases mul_self_eq_mul_self_iff.1 hs2 with h1 | h1 <;> rw [h1]
    exact abs_neg s
  have hb : beta (Fintype.card (Grp ms)) k lam (∑ x, (D x : ℤ)) = beta ms.prod k lam s := by
    simp only [beta, habs, hcard]
  obtain ⟨-, c, hc⟩ := pointmass_beta hD hnm hn₁ (by rw [hcard]; exact htv)
    (hdiv _ hD.autocorr) (hb ▸ hβ)
  have hD' := hD.translate c
  have hsum' : ∑ x, (D (x + c) : ℤ) = ∑ x, (D x : ℤ) :=
    Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl
  rcases mul_self_eq_mul_self_iff.1 hs2 with h1 | h1
  · exact orbitExhaust_sound hex inst ⟨_, hD', hc, hsum'.trans h1⟩
  · refine orbitExhaust_sound hex inst ⟨_, hD'.neg, fun x => congrArg Neg.neg (hc x), ?_⟩
    simp only [SignType.coe_neg, Finset.sum_neg_distrib, hsum', h1, neg_neg]

end Rows

end SignedDifferenceSets.JohnsonA
