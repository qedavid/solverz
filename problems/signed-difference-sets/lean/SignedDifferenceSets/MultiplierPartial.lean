module

public import SignedDifferenceSets.CosetSearchWitt
public import SignedDifferenceSets.MultiplierSelfConj
public import SignedDifferenceSets.Symmetry

/-!
# The partial multiplier theorem on quotients (MF)

Let `a : G → ℤ` have autocorrelation `n·[g = 0] + μ`, `|a| ≤ c`, `Σ a = s`, `|G|` prime to
`n = n₁ m`, and `t` prime to `|G|` a power of each prime of `n₁` on `G`. Then
`W = a^(t) a^(−1) − μ G` is divisible by `n₁` (`pow_dvd_cross` per prime, CRT), and `S = W / n₁`
has `S S^(−1) = m²`, `Σ S = m` and, by the complement `c − a ≥ 0`, `S ≥ −L` when
`c² |G| − 2cs + μ < n₁ (L + 1)`. If every such `S` is a point mass `m [g]` (`PointMass`), then
`W = n [g]`, `t` is a multiplier (`n a^(t) = W a`) and fixes the translate of `a` with centroid
`0`. `PointMass` follows from C9 for `S` itself (`n = m²`, `μ = 0`: a translate of `S` is fixed
by `t'`, a power of each prime of `m`) and `trivCheck`, a kernel search over the cycles of `t'`:
every choice in `[−L, m]` with `Σ = m` and `Σ x² = m²` has `Σ |x| = m`, so `S ≥ 0` is one point.
Rows (`MFRow`): MF on a quotient `Grp ds`, then the coset search on a quotient `Grp es` of it.
The ℤ[G] identities copy `exists_multiplier_of_dvd_cross` (`MultiplierSelfConj.lean`).
Credit: McFarland 1970 (Gordon–Schmidt survey, Result 1.4) and Leung–Ma–Schmidt 2014, Thm 1.4,
for difference sets; the SDS form through the complement bound: hand-over H128 (round F2).
-/

@[expose] public section

open AddMonoidAlgebra

namespace SignedDifferenceSets

namespace MF

/-- Every `u` with `u u^(−1) = m²`, `Σ u = m` and `u ≥ −L` is a point mass `m [g]`. -/
def PointMass (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (m L : ℤ) : Prop :=
  ∀ u : G → ℤ, (∀ g, ∑ y, u y * u (y + g) = (if g = 0 then m * m else 0) + 0) →
    ∑ y, u y = m → (∀ y, -L ≤ u y) → ∃ g, ∀ y, u y = if y = g then m else 0

section Integer

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- The complement bound: `c − a ≥ 0` gives `Σ a(σ⁻¹(h + g)) a h ≥ 2cs − c² |G|`. -/
theorem cross_ge {a : G → ℤ} {c : ℕ} (hb : ∀ x, |a x| ≤ c) {s : ℤ} (hs : ∑ x, a x = s)
    (σ : G ≃+ G) (g : G) :
    2 * c * s - c * c * Fintype.card G ≤ ∑ h, a (σ.symm (h + g)) * a h := by
  have h0 : 0 ≤ ∑ h, ((c : ℤ) - a (σ.symm (h + g))) * ((c : ℤ) - a h) :=
    Finset.sum_nonneg fun h _ => mul_nonneg (by linarith [(abs_le.1 (hb (σ.symm (h + g)))).2])
      (by linarith [(abs_le.1 (hb h)).2])
  have e1 : ∑ h, a (σ.symm (h + g)) = s := by
    rw [← hs]
    exact Fintype.sum_equiv ((Equiv.addRight g).trans σ.symm.toEquiv) _ _ fun _ => rfl
  have e2 : ∑ h, ((c : ℤ) - a (σ.symm (h + g))) * ((c : ℤ) - a h) =
      ∑ h, ((c : ℤ) * c - c * a (σ.symm (h + g)) - c * a h + a (σ.symm (h + g)) * a h) :=
    Finset.sum_congr rfl fun h _ => by ring
  rw [e2] at h0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1, hs,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  linarith

/-- MF for integer vectors: `t` is a multiplier, `a x = a (t x − g)`. -/
theorem exists_multiplier_of_partial {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0)
    (hcop : IsCoprime (Fintype.card G : ℤ) n) {n₁ m : ℤ} (hnm : n = n₁ * m) (hn₁ : 0 < n₁)
    {c : ℕ} (hb : ∀ x, |a x| ≤ c) {s : ℤ} (hs : ∑ x, a x = s) {L : ℤ}
    (hL : (c : ℤ) * c * Fintype.card G - 2 * c * s + μ < n₁ * (L + 1))
    (hpt : PointMass G m L) {t : ℕ} (htv : Nat.Coprime t (Fintype.card G))
    (ht : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n₁ → ∃ f : ℕ, ∀ x : G, t • x = p ^ f • x) :
    ∃ g : G, ∀ x, a x = a (t • x - g) := by
  have hinj : Function.Injective fun x : G => t • x := by
    simpa only [natCast_zsmul] using
      zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 htv)
  let σ : G ≃+ G := AddEquiv.ofBijective (AddMonoidHom.mk' (fun x : G => t • x) (smul_add t))
    (Finite.injective_iff_bijective.1 hinj)
  have hσ (x : G) : σ x = t • x := rfl
  have ha' := autocorr_comp ha σ.symm
  obtain ⟨w, hw⟩ : ∃ w : G → ℤ, w = fun g => ∑ h, a (σ.symm (h + g)) * a h - μ := ⟨_, rfl⟩
  -- `n₁ ∣ w`: `q^(v_q n) ∣ w` for each prime `q ∣ n₁`
  have hn₁n : n₁ ∣ n := ⟨m, hnm⟩
  have hnw (g : G) : n₁ ∣ w g := by
    rw [hw]
    refine dvd_of_forall_prime_pow_dvd hn₁.ne' fun q hq hqn₁ => ?_
    have hqn : (q : ℤ) ∣ n := hqn₁.trans hn₁n
    have hqv : ¬ (q : ℤ) ∣ Fintype.card G := fun h => hq.one_lt.ne' (by
      have := Int.isUnit_iff_natAbs_eq.1 (hcop.isUnit_of_dvd' h hqn)
      simpa using this)
    obtain ⟨f, hf⟩ := ht q hq hqn₁
    refine ⟨n.natAbs.factorization q,
      pow_dvd_cross ha hq ?_ hqv σ (fun x => (hσ x).trans (hf x)) g, fun h => ?_⟩
    · exact_mod_cast Int.natCast_dvd.2 (Nat.ordProj_dvd n.natAbs q)
    · exact Nat.pow_succ_factorization_not_dvd (Int.natAbs_ne_zero.2 hn0) hq
        (Int.natCast_dvd.1 (by exact_mod_cast h.trans hn₁n))
  have hnw' (g : G) : ∃ c, w g = n₁ * c := hnw g
  choose u hu using hnw'
  -- identities in `ℤ[G]`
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
  -- `w w^(−1) = n²` and `Σ w = n`, coefficientwise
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
  -- `u = w / n₁`: `u u^(−1) = m²`, `Σ u = m`, `u ≥ −L`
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
    have h1 := cross_ge hb hs σ y
    have h2 := hu y
    rw [hw] at h2
    by_contra hlt
    have h3 : n₁ * u y ≤ n₁ * (-L - 1) := mul_le_mul_of_nonneg_left (by omega) hn₁.le
    linarith
  obtain ⟨g, hg⟩ := hpt u hu_ac hu_sum hu_ge
  -- `n a^(t) = w a = n [g] a`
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

/-- MF with a fixed translate: the translate of `a` with centroid `0` is fixed by every `t` of
`exists_multiplier_of_partial` at once. -/
theorem exists_translate_fixed_of_partial {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0)
    (hcop : IsCoprime (Fintype.card G : ℤ) n) {n₁ m : ℤ} (hnm : n = n₁ * m) (hn₁ : 0 < n₁)
    {c : ℕ} (hb : ∀ x, |a x| ≤ c) {s : ℤ} (hs : ∑ x, a x = s) {L : ℤ}
    (hL : (c : ℤ) * c * Fintype.card G - 2 * c * s + μ < n₁ * (L + 1))
    (hpt : PointMass G m L) :
    ∃ c₀ : G, ∀ t : ℕ, Nat.Coprime t (Fintype.card G) →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ n₁ → ∃ f : ℕ, ∀ x : G, t • x = p ^ f • x) →
        ∀ x, a (t • x + c₀) = a (x + c₀) := by
  have hs2 := sum_sq_of_autocorr ha
  rw [hs] at hs2
  have hsv : IsCoprime s (Fintype.card G : ℤ) := by
    rw [← IsCoprime.pow_left_iff (m := 2) two_pos, hs2]
    exact hcop.symm.add_mul_right_left μ
  have hsinj := zsmul_injective_of_isCoprime hsv
  obtain ⟨α, β, hαβ⟩ := hsv
  have hv (y : G) : (Fintype.card G : ℤ) • y = 0 := by rw [natCast_zsmul, card_nsmul_eq_zero]
  refine ⟨α • ∑ x, a x • x, fun t htv ht x => ?_⟩
  set c₀ := α • ∑ x, a x • x with hc₀
  have hac := autocorr_translate ha c₀
  have hsum : ∑ x, a (x + c₀) = s := by
    rw [← hs]; exact Fintype.sum_equiv (Equiv.addRight c₀) _ _ (fun _ => rfl)
  obtain ⟨g, hg⟩ := exists_multiplier_of_partial hac hn0 hcop hnm hn₁ (fun x => hb _) hsum hL hpt
    htv ht
  -- the centroid of the translate is `0`
  have hcen : ∑ x, a (x + c₀) • x = 0 := by
    calc ∑ x, a (x + c₀) • x = ∑ y, a y • (y - c₀) :=
          Fintype.sum_equiv (Equiv.addRight c₀) _ _ (fun x => by simp)
      _ = ∑ y, a y • y - s • c₀ := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs]
      _ = 0 := by
          rw [sub_eq_zero, hc₀, smul_smul]
          calc ∑ y, a y • y = (α * s + β * Fintype.card G) • ∑ y, a y • y := by
                rw [hαβ, one_smul]
            _ = (s * α) • ∑ y, a y • y := by
                rw [add_smul, mul_smul β, hv, smul_zero, add_zero, mul_comm]
  -- so `g = 0`
  have hbij : Function.Bijective fun x : G => t • x :=
    Finite.injective_iff_bijective.1 (by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 htv))
  have hsg : s • g = s • (0 : G) := by
    rw [smul_zero]
    calc s • g = ∑ y, a (y - g + c₀) • y - ∑ y, a (y + c₀) • y := by
          rw [hcen, sub_zero]
          calc s • g = ∑ z, a (z + c₀) • (z + g) := by
                simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, hcen,
                  zero_add]
            _ = ∑ y, a (y - g + c₀) • y :=
                Fintype.sum_equiv (Equiv.addRight g) _ _ (fun z => by simp)
      _ = ∑ x, a (t • x - g + c₀) • (t • x) - ∑ y, a (y + c₀) • y := by
          rw [hbij.sum_comp (fun y => a (y - g + c₀) • y)]
      _ = t • ∑ x, a (x + c₀) • x - ∑ y, a (y + c₀) • y := by
          rw [Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hg x, smul_comm]
      _ = 0 := by rw [hcen, smul_zero, sub_zero]
  have hg0 : g = 0 := hsinj hsg
  rw [hg x, hg0, sub_zero]

omit [AddCommGroup G] in
/-- An integer `u ≥ 0` with `Σ u = m` and `Σ u² = m²` is a point mass. -/
theorem exists_eq_ite_of_nonneg {u : G → ℤ} {m : ℤ} (h0 : ∀ y, 0 ≤ u y) (h1 : ∑ y, u y = m)
    (h2 : ∑ y, u y * u y = m * m) (hm : 0 < m) : ∃ g, ∀ y, u y = if y = g then m else 0 := by
  have hle (y : G) : u y ≤ m := h1 ▸ Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ y)
  obtain ⟨g, hg⟩ : ∃ g, u g ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    simp only [hcon, Finset.sum_const_zero] at h1
    omega
  have hzero (y : G) (hy : y ≠ g) : u y = 0 := by
    by_contra hy0
    have hgy : u g + u y ≤ m := by
      rw [← h1, ← Finset.sum_pair (f := u) (Ne.symm hy)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => h0 x
    have hpos : 0 < u g * u y :=
      mul_pos (lt_of_le_of_ne (h0 g) (Ne.symm hg)) (lt_of_le_of_ne (h0 y) (Ne.symm hy0))
    have hbd (x : G) : u x * u x ≤ u x * m - (if x = g then u g * u y else 0) := by
      split_ifs with hx
      · subst hx
        nlinarith [h0 x, h0 y]
      · nlinarith [h0 x, hle x]
    have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hbd x
    rw [h2, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, Finset.sum_ite_eq'] at hs
    simp only [Finset.mem_univ, ite_true] at hs
    linarith
  refine ⟨g, fun y => ?_⟩
  split_ifs with hy
  · subst hy
    rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      Finset.sum_eq_zero fun x hx => hzero x (Finset.ne_of_mem_erase hx), add_zero]
  · exact hzero y hy

end Integer

/-! ### The point-mass search -/

open CosetSearch OrbitSearch

/-- Values `−L, …, m` for classes of sizes `zs`, with the running sum, square sum and absolute
sum: `true` when every completion with `Σ = m` and `Σ x² = m²` has `Σ |x| = m`. A value that takes
the square sum past `m²` is cut. -/
def trivGo (L : ℕ) (m : ℤ) : List ℕ → ℤ → ℤ → ℤ → Bool
  | [], su, sq, ab => !(su == m && sq == m * m) || ab == m
  | z :: zs, su, sq, ab => (List.range (L + m.toNat + 1)).all fun i =>
      decide (m * m < sq + z * (((i : ℤ) - L) * ((i : ℤ) - L))) ||
        trivGo L m zs (su + z * ((i : ℤ) - L)) (sq + z * (((i : ℤ) - L) * ((i : ℤ) - L)))
          (ab + z * |(i : ℤ) - L|)

theorem trivGo_sound {L : ℕ} {m : ℤ} (τ : ℕ → ℤ) :
    ∀ (cls : List (ℕ × ℕ)) (su sq ab : ℤ), trivGo L m (cls.map Prod.snd) su sq ab = true →
      (∀ cz ∈ cls, -(L : ℤ) ≤ τ cz.1 ∧ τ cz.1 ≤ m) →
      su + wsum τ cls = m → sq + wsum (fun r => τ r * τ r) cls = m * m →
      ab + wsum (fun r => |τ r|) cls = m
  | [], su, sq, ab, h, _, h1, h2 => by
    simp only [wsum, add_zero] at h1 h2 ⊢
    simp only [List.map_nil, trivGo, h1, h2, beq_self_eq_true, Bool.and_self, Bool.not_true,
      Bool.false_or, beq_iff_eq] at h
    exact h
  | (r, z) :: cls, su, sq, ab, h, hb, h1, h2 => by
    simp only [List.map_cons, trivGo, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at h
    have hb' : -(L : ℤ) ≤ τ r ∧ τ r ≤ m := hb (r, z) List.mem_cons_self
    obtain ⟨hlo, hhi⟩ := hb'
    have hi : (τ r + L).toNat < L + m.toNat + 1 := by omega
    have hx : (((τ r + L).toNat : ℕ) : ℤ) - L = τ r := by omega
    have hcase := h _ hi
    rw [hx] at hcase
    simp only [wsum] at h1 h2 ⊢
    rcases hcase with hcut | hrest
    · have := wsum_sq_nonneg τ cls
      have hz : (0 : ℤ) ≤ z * (τ r * τ r) := mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)
      linarith
    · have := trivGo_sound τ cls _ _ _ hrest (fun cz hcz => hb cz (List.mem_cons_of_mem _ hcz))
        (by linarith) (by linarith)
      linarith

/-- The point-mass check on the numbers `0, …, v − 1`: the cycles of `t` labelled (`labelsOK`)
and `trivGo` over their sizes. -/
def trivCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (t L : ℕ) (m : ℤ) : Bool :=
  cycLabelsOK v add t &&
    trivGo L m ((classes v (cycLab v add t) (cycDist v add t)).map Prod.snd) 0 0 0

theorem trivCheck_sound {v : ℕ} {add : ℕ → ℕ → ℕ} {t L : ℕ} {m : ℤ}
    (h : trivCheck v add t L m = true) (f : ℕ → ℤ)
    (hinv : ∀ y < v, f (mulIdx add y t t) = f y) (hb : ∀ y < v, -(L : ℤ) ≤ f y ∧ f y ≤ m)
    (hs : ∑ y ∈ Finset.range v, f y = m) (hq : ∑ y ∈ Finset.range v, f y * f y = m * m) :
    ∑ y ∈ Finset.range v, |f y| = m := by
  simp only [trivCheck, Bool.and_eq_true] at h
  obtain ⟨hl, hg⟩ := h
  have hlab := labelsOK_spec (f := f) hl hinv
  have hw (F : ℤ → ℤ) := sum_range_eq_wsum hlab F
  have hlt : ∀ cz ∈ classes v (cycLab v add t) (cycDist v add t), cz.1 < v := fun cz hcz => by
    simp only [classes, List.mem_map, roots, List.mem_filter, List.mem_range] at hcz
    obtain ⟨r, ⟨hr, _⟩, rfl⟩ := hcz
    exact hr
  have := trivGo_sound f _ 0 0 0 hg (fun cz hcz => hb _ (hlt cz hcz))
    (by rw [zero_add]; exact (hw fun x => x).symm.trans hs)
    (by rw [zero_add]; exact (hw fun x => x * x).symm.trans hq)
  rw [zero_add] at this
  exact (hw fun x => |x|).trans this

section Group

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [Indexed H]

/-- `PointMass` from C9 for `u` (a translate fixed by `t`, a power of each prime of `m` on `H`)
and `trivCheck` on `H`'s numbers. -/
theorem pointMass_of_trivCheck {m : ℤ} (hm : 0 < m) (hcop : IsCoprime (Fintype.card H : ℤ) m)
    {t L : ℕ} (htv : Nat.Coprime t (Fintype.card H))
    (ht : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x)
    (h : trivCheck (Indexed.size H) (Indexed.addIdx H) t L m = true) : PointMass H m L := by
  intro u hu hus hul
  obtain ⟨c, hc⟩ := exists_translate_fixed_of_autocorr' hu (mul_ne_zero hm.ne' hm.ne')
    (hcop.mul_right hcop)
  have hfix := hc t htv fun p hp hpm =>
    ht p hp (((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hpm).elim id id)
  set u' : H → ℤ := fun x => u (x + c) with hu'
  have hsum : ∑ x, u' x = m := by
    rw [← hus]; exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl
  have hsq : ∑ x, u' x * u' x = m * m := by
    have h0 := hu 0
    simp only [add_zero, ite_true] at h0
    rw [← h0]
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl
  have hbd (x : H) : -(L : ℤ) ≤ u' x ∧ u' x ≤ m := by
    refine ⟨hul _, ?_⟩
    have h1 : u' x * u' x ≤ m * m :=
      hsq ▸ Finset.single_le_sum (fun y _ => mul_self_nonneg (u' y)) (Finset.mem_univ x)
    nlinarith
  let f : ℕ → ℤ := fun y =>
    if hy : y < Indexed.size H then u' (Indexed.equiv.symm ⟨y, hy⟩) else 0
  have hfe (x : H) : f (Indexed.equiv x) = u' x := by simp [f]
  have hsurj (y : ℕ) (hy : y < Indexed.size H) : ∃ x : H, (Indexed.equiv x : ℕ) = y :=
    ⟨Indexed.equiv.symm ⟨y, hy⟩, by simp⟩
  have hsumF (F : ℤ → ℤ) : ∑ y ∈ Finset.range (Indexed.size H), F (f y) = ∑ x, F (u' x) := by
    rw [← sum_equiv (G := H) fun y => F (f y)]
    simp only [hfe]
  have habs := trivCheck_sound h f (fun y hy => by
      obtain ⟨x, rfl⟩ := hsurj y hy
      rw [← Indexed.equiv_nsmul x t t le_rfl, hfe, hfe]
      exact hfix x)
    (fun y hy => by obtain ⟨x, rfl⟩ := hsurj y hy; rw [hfe]; exact hbd x)
    (by rw [hsumF fun x => x]; exact hsum) (by rw [hsumF fun x => x * x]; exact hsq)
  rw [hsumF fun x => |x|] at habs
  -- `Σ |u'| = Σ u'`, so `u' ≥ 0`
  have h0 (x : H) : 0 ≤ u' x := by
    have hz : ∑ y, (|u' y| - u' y) = 0 := by rw [Finset.sum_sub_distrib, habs, hsum, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.2 (le_abs_self (u' y))).1
      hz x (Finset.mem_univ x)
    have := abs_nonneg (u' x)
    linarith
  obtain ⟨g, hg⟩ := exists_eq_ite_of_nonneg h0 hsum hsq hm
  refine ⟨g + c, fun y => ?_⟩
  have := hg (y - c)
  simp only [hu', sub_add_cancel] at this
  rw [this]
  simp only [sub_eq_iff_eq_add]

omit [AddCommGroup H] [Indexed H] in
/-- An integer `u` with `Σ u = m`, `Σ u² = m²` and some `|u x| ≥ m > 0` is the point mass
`m [x]`. -/
theorem eq_ite_of_large {u : H → ℤ} {m : ℤ} (hm : 0 < m) (h1 : ∑ y, u y = m)
    (h2 : ∑ y, u y * u y = m * m) {x : H} (hx : m ≤ |u x|) :
    ∀ y, u y = if y = x then m else 0 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun y => u y * u y) (Finset.mem_univ x)
  have hxx : m * m ≤ u x * u x := by
    have := mul_self_le_mul_self hm.le hx
    rwa [abs_mul_abs_self] at this
  have hnn : 0 ≤ ∑ y ∈ Finset.univ.erase x, u y * u y :=
    Finset.sum_nonneg fun y _ => mul_self_nonneg _
  have hrest : ∑ y ∈ Finset.univ.erase x, u y * u y = 0 := by linarith
  have hzero : ∀ y ∈ Finset.univ.erase x, u y = 0 := fun y hy =>
    mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg (u y)).1
      hrest y hy)
  have hsum := Finset.add_sum_erase Finset.univ u (Finset.mem_univ x)
  rw [Finset.sum_eq_zero hzero, add_zero, h1] at hsum
  intro y
  split_ifs with hy
  · rw [hy, hsum]
  · exact hzero y (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩)

/-- `PointMass` from C9 for `u` and the coset search on `u` (`cosetCheck` with `c = m − 1`,
`k = m²`, `λ = 0`, `s = m`): a fixed translate with a value `±m` is a point mass, and the search
leaves none with `|u| ≤ m − 1`, `Σ u² = m²` and correlation `0` at every shift. -/
theorem pointMass_of_cosetCheck {m : ℕ} (hm : 2 ≤ m)
    (hmc : m = 2 ∨ m * m ≤ Fintype.card H * (m - 2)) (hcop : IsCoprime (Fintype.card H : ℤ) m)
    {t : ℕ} (htv : Nat.Coprime t (Fintype.card H))
    (ht : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x) (L : ℤ)
    (h : cosetCheck (Indexed.size H) (Indexed.addIdx H) (m - 1) (m * m) 0 t m = true) :
    PointMass H m L := by
  intro u hu hus _
  have hm0 : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨c, hc⟩ := exists_translate_fixed_of_autocorr' hu (mul_ne_zero hm0.ne' hm0.ne')
    (hcop.mul_right hcop)
  have hfix := hc t htv fun p hp hpm =>
    ht p hp (((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hpm).elim id id)
  set u' : H → ℤ := fun x => u (x + c) with hu'
  have hsum : ∑ x, u' x = m := by
    rw [← hus]; exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl
  have hsq : ∑ x, u' x * u' x = m * m := by
    have h0 := hu 0
    simp only [add_zero, ite_true] at h0
    rw [← h0]
    exact Fintype.sum_equiv (Equiv.addRight c) _ _ fun _ => rfl
  by_cases hbig : ∃ x, (m : ℤ) ≤ |u' x|
  · obtain ⟨x, hx⟩ := hbig
    have hpm := eq_ite_of_large hm0 hsum hsq hx
    refine ⟨x + c, fun y => ?_⟩
    have := hpm (y - c)
    simp only [hu', sub_add_cancel] at this
    rw [this]
    simp only [sub_eq_iff_eq_add]
  exfalso
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hb (x : H) : |u' x| ≤ ((m - 1 : ℕ) : ℤ) := by
    rw [hm1]
    have := not_le.1 fun hx => hbig ⟨x, hx⟩
    omega
  have habs (x : ℤ) : |x| ≤ x * x := by
    rcases eq_or_lt_of_le (abs_nonneg x) with h0 | h0
    · rw [← h0]; exact mul_self_nonneg x
    · rw [← abs_mul_abs_self]; nlinarith
  have hpar (x : ℤ) : (2 : ℤ) ∣ x * x - |x| := by
    rw [← abs_mul_abs_self, show |x| * |x| - |x| = |x| * (|x| - 1) by ring]
    exact even_iff_two_dvd.1 (Int.even_mul_pred_self _)
  refine false_of_cosetCheck h (a := u') ?_ ?_ hfix (by exact_mod_cast hsum)
  · exact
      { bound := hb
        sq := by rw [hsq]; push_cast; ring
        corr := fun g hg => by
          have := autocorr_translate hu c g
          simp only [hg, ite_false, add_zero] at this
          rw [zero_mul]
          exact this
        abs := by
          push_cast
          rw [← hsq]
          exact Finset.sum_le_sum fun x _ => habs (u' x)
        parity := by
          push_cast
          rw [← hsq, ← Finset.sum_sub_distrib]
          exact Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun x _ => hpar (u' x)) }
  · rcases hmc with rfl | hmc
    · have e : ((2 * 2 : ℕ) : ℤ) = ∑ x, u' x * u' x := by rw [hsq]; norm_num
      rw [e]
      refine Finset.sum_le_sum fun x _ => ?_
      have hx := abs_le.1 (hb x)
      norm_num at hx
      have : u' x = -1 ∨ u' x = 0 ∨ u' x = 1 := by omega
      rcases this with h' | h' | h' <;> rw [h'] <;> norm_num [maxMarked]
    · have hmm (x : ℤ) : (m : ℤ) - 2 ≤ maxMarked ((m - 1 : ℕ) : ℤ) x := by
        rw [hm1]; unfold maxMarked; split_ifs <;> omega
      calc ((m * m : ℕ) : ℤ) ≤ Fintype.card H * ((m : ℤ) - 2) := by
            have : ((m * m : ℕ) : ℤ) ≤ ((Fintype.card H * (m - 2) : ℕ) : ℤ) := by
              exact_mod_cast hmc
            push_cast [Nat.cast_sub (by omega : 2 ≤ m)] at this
            exact this
        _ = ∑ _x : H, ((m : ℤ) - 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ x, maxMarked ((m - 1 : ℕ) : ℤ) (u' x) := Finset.sum_le_sum fun x _ => hmm (u' x)

end Group

/-! ### Coset sums -/

section Contract

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H]

omit [Fintype H] in
/-- The coset sums of `−D` are the negated coset sums. -/
theorem contract_neg (φ : G →+ H) (D : G → SignType) (h : H) :
    contract φ (fun x => -D x) h = -contract φ D h := by
  simp only [contract, SignType.coe_neg, Finset.sum_neg_distrib]

/-- The coset sums add up to `Σ D`. -/
theorem sum_contract (φ : G →+ H) (D : G → SignType) :
    ∑ h, contract φ D h = ∑ x, (D x : ℤ) :=
  sum_fibre φ fun x => (D x : ℤ)

/-- The coset sums along a composite map add up the coset sums along the first map
(`MaDescentFull.contract_comp`). -/
theorem contract_comp_sum {K : Type*} [AddCommGroup K] [DecidableEq K] (φ : G →+ H)
    (ψ : H →+ K) (D : G → SignType) (l : K) :
    contract (ψ.comp φ) D l = ∑ h ∈ Finset.univ.filter (fun h => ψ h = l), contract φ D h := by
  simp only [contract, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun x => ψ (φ x) = l))
    (t := Finset.univ.filter (fun h => ψ h = l)) (g := φ) (fun x hx => by simpa using hx)]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  constructor
  · exact fun hx => hx.2
  · intro hx
    exact ⟨by rw [hx, hh], hx⟩

set_option linter.unusedFintypeInType false in
/-- A translate of the coset sums on `H` fixed by `t` stays fixed on a quotient `K` of `H` on
which `t` is injective. -/
theorem contract_comp_fixed {K : Type*} [AddCommGroup K] [DecidableEq K] (φ : G →+ H)
    (ψ : H →+ K) (D : G → SignType) {t : ℕ} (hH : Function.Bijective fun x : H => t • x)
    (hK : Function.Injective fun x : K => t • x) {c₀ : H}
    (hfix : ∀ h, contract φ D (t • h + c₀) = contract φ D (h + c₀)) (l : K) :
    contract (ψ.comp φ) D (t • l + ψ c₀) = contract (ψ.comp φ) D (l + ψ c₀) := by
  rw [contract_comp_sum, contract_comp_sum, Finset.sum_filter, Finset.sum_filter]
  let e : H ≃ H := (Equiv.ofBijective _ hH).trans (Equiv.addRight c₀)
  calc ∑ h, (if ψ h = t • l + ψ c₀ then contract φ D h else 0)
      = ∑ h, (if ψ (e h) = t • l + ψ c₀ then contract φ D (e h) else 0) :=
        (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = ∑ h, (if ψ h = l then contract φ D (h + c₀) else 0) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have hiff : t • ψ h = t • l ↔ ψ h = l := ⟨fun h' => hK h', fun h' => by rw [h']⟩
        simp only [e, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.coe_addRight, map_add,
          map_nsmul, add_left_inj, hiff, hfix h]
    _ = ∑ h, (if ψ h = l + ψ c₀ then contract φ D h else 0) :=
        Fintype.sum_equiv (Equiv.addRight c₀) _ _ fun h => by simp

end Contract

end MF

open MF CosetSearch OrbitSearch

/-! ### Rows -/

/-- `m = n / n₁` for the row's `n = k − λ`. -/
def mfM (k : ℕ) (lam : ℤ) (n₁ : ℕ) : ℕ := ((k : ℤ) - lam).toNat / n₁

/-- The point-mass check on the quotient `Grp ds`: `trivCheck` (sizes and the lower bound) or the
coset search on `S` (exact correlations). -/
def pointSearch (ds : List ℕ) (t L m : ℕ) : Bool :=
  onGrp ds fun v add => trivCheck v add t L m || cosetCheck v add (m - 1) (m * m) 0 t m

/-- A row `Grp ms`, `k`, `λ` for MF: `Grp ds` a quotient (fibres `c`) of order prime to
`n = k − λ > 0`; `n₁ ∣ n`; `t` prime to `|Grp ds|` and `|Grp es|` and a power of each prime of `n₁`
on every factor of `ds`; `t'` prime to `|Grp ds|` and a power of each prime of `m = n / n₁`;
`s ≥ 0` with `s² = k + λ (v − 1)` (C1) and `c² |Grp ds| − 2cs + λc < n₁ (L + 1)`; `Grp es` a
quotient of `Grp ds` (fibres `c₂` over `Grp ms`). All by trial division, for `decide +kernel`. -/
def MFRow (ms ds es : List ℕ) (c c₂ k : ℕ) (lam : ℤ) (n₁ L t t' : ℕ) (s : ℤ) : Prop :=
  Dvds ds ms ∧ Dvds es ds ∧ ms.prod = c * ds.prod ∧ ms.prod = c₂ * es.prod ∧
    0 < (k : ℤ) - lam ∧ Nat.Coprime ds.prod ((k : ℤ) - lam).toNat ∧
    0 < n₁ ∧ ((k : ℤ) - lam).toNat % n₁ = 0 ∧
    Nat.Coprime t ds.prod ∧ Nat.Coprime t es.prod ∧
    (∀ p ∈ List.range (n₁ + 1), n₁ % p = 0 → IsPrimeTD p →
      ∃ f ∈ List.range ds.prod, ∀ d ∈ ds, t % d = p ^ f % d) ∧
    Nat.Coprime t' ds.prod ∧
    (∀ p ∈ List.range (mfM k lam n₁ + 1), mfM k lam n₁ % p = 0 → IsPrimeTD p →
      ∃ f ∈ List.range ds.prod, ∀ d ∈ ds, t' % d = p ^ f % d) ∧
    0 ≤ s ∧ s * s = k + lam * ((ms.prod : ℤ) - 1) ∧
    (c : ℤ) * c * ds.prod - 2 * c * s + lam * c < n₁ * ((L : ℤ) + 1) ∧
    2 ≤ mfM k lam n₁ ∧
    (mfM k lam n₁ = 2 ∨ mfM k lam n₁ * mfM k lam n₁ ≤ ds.prod * (mfM k lam n₁ - 2))

instance (ms ds es : List ℕ) (c c₂ k : ℕ) (lam : ℤ) (n₁ L t t' : ℕ) (s : ℤ) :
    Decidable (MFRow ms ds es c c₂ k lam n₁ L t t' s) := by
  unfold MFRow; infer_instance

/-- An MF row has no SDS: MF fixes a translate of the coset sums on `Grp ds` by `t` (its
`PointMass` from `pointSearch`), the fixed translate passes to `Grp es`, and the coset search
there finds nothing. -/
theorem not_hasSDS_of_mfRow {ms ds es : List ℕ} {c c₂ k : ℕ} {lam : ℤ} {n₁ L t t' : ℕ}
    {s : ℤ} (h : MFRow ms ds es c c₂ k lam n₁ L t t' s)
    (hp : pointSearch ds t' L (mfM k lam n₁) = true)
    (hs : cosetSearch es c₂ k lam t s = true) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D₀, hD₀⟩
  obtain ⟨hdv, hde, hprod, hprod₂, hn, hcop, hn₁, hn₁n, htH, htE, hpf, ht'H, hpf', hs0, hss,
    hL, hm2, hmc⟩ := h
  obtain ⟨hds, hchk⟩ := onGrp_spec hp
  obtain ⟨hes, hchk₂⟩ := onGrp_spec hs
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  let _ : Fintype (Grp es) := Grp.fintype es hes
  have hφ := quot_surjective ms ds hdv
  have hψ := quot_surjective ds es hde
  set φ := quot ms ds hdv
  set ψ := quot ds es hde
  have hcard : Fintype.card (Grp ms) = c * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  have hcard₂ : Fintype.card (Grp ms) = c₂ * Fintype.card (Grp es) := by
    rw [Grp.card_eq, Grp.card_eq, hprod₂]
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hNpos : 0 < ((k : ℤ) - lam).toNat := by omega
  obtain ⟨m, hm⟩ : n₁ ∣ ((k : ℤ) - lam).toNat := Nat.dvd_of_mod_eq_zero hn₁n
  have hmM : mfM k lam n₁ = m := by
    rw [mfM, hm, Nat.mul_div_cancel_left _ hn₁]
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; omega
  rw [hmM] at hchk hpf' hm2 hmc
  have hnm : (k : ℤ) - lam = (n₁ : ℤ) * (m : ℤ) := by rw [hnz, hm]; push_cast; ring
  have hcopZ : IsCoprime (Fintype.card (Grp ds) : ℤ) ((k : ℤ) - lam) := by
    rw [Grp.card_eq, hnz]
    exact Nat.isCoprime_iff_coprime.2 hcop
  have hcopm : IsCoprime (Fintype.card (Grp ds) : ℤ) (m : ℤ) :=
    hcopZ.of_isCoprime_of_dvd_right ⟨n₁, by rw [hnm, mul_comm]⟩
  have hc1 : 1 ≤ c := one_le_of_card hcard
  -- MF on `Grp ds` for an SDS whose coset sums add up to `s`
  have key : ∀ D : Grp ms → SignType, IsSDS k lam D → ∑ h, contract φ D h = s → False := by
    intro D hD hsum
    set a := contract φ D
    have ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then (k : ℤ) - lam else 0) + lam * c := by
      intro g
      by_cases hg : g = 0
      · subst hg
        simp only [add_zero, ite_true]
        rw [hD.contract_sq φ, card_fibre_eq hφ hcard, Nat.cast_sub hc1, Nat.cast_one]
        ring
      · rw [hD.contract_autocorr φ g hg, card_fibre_eq hφ hcard, ite_eq_right hg, zero_add]
    have hb (x : Grp ds) : |a x| ≤ c := by
      have := abs_contract_le φ D x
      rwa [card_fibre_eq hφ hcard] at this
    have ht' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m : ℤ) →
        ∃ f : ℕ, ∀ x : Grp ds, t' • x = p ^ f • x := fun p hp hpm => by
      have hpm' : p ∣ m := Int.natCast_dvd_natCast.1 hpm
      obtain ⟨f, -, hf⟩ := hpf' p
        (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hm0 hpm')))
        (Nat.mod_eq_zero_of_dvd hpm') (isPrimeTD_of_prime hp)
      exact ⟨f, Grp.nsmul_eq_of_mod ds hf⟩
    have hpt : PointMass (Grp ds) m L := by
      rcases Bool.or_eq_true_iff.1 hchk with hA | hB
      · exact @pointMass_of_trivCheck (Grp ds) _ _ _ (Grp.indexed ds hds) _
          (by exact_mod_cast hm0) hcopm _ _ (by rw [Grp.card_eq]; exact ht'H) ht' hA
      · exact @pointMass_of_cosetCheck (Grp ds) _ _ _ (Grp.indexed ds hds) _ hm2
          (by rw [Grp.card_eq]; exact hmc) hcopm _ (by rw [Grp.card_eq]; exact ht'H) ht' _ hB
    have hLc : (c : ℤ) * c * Fintype.card (Grp ds) - 2 * c * s + lam * c <
        (n₁ : ℤ) * ((L : ℤ) + 1) := by
      rw [Grp.card_eq]; exact hL
    obtain ⟨c₀, hc₀⟩ := exists_translate_fixed_of_partial ha (by omega) hcopZ hnm
      (by exact_mod_cast hn₁) hb hsum hLc hpt
    have hfix := hc₀ t (by rw [Grp.card_eq]; exact htH) fun p hp hpn => by
      have hpn' : p ∣ n₁ := Int.natCast_dvd_natCast.1 hpn
      obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn₁ hpn')))
        (Nat.mod_eq_zero_of_dvd hpn') (isPrimeTD_of_prime hp)
      exact ⟨f, Grp.nsmul_eq_of_mod ds hf⟩
    -- the fixed translate on `Grp es`
    have hH : Function.Bijective fun x : Grp ds => t • x :=
      Finite.injective_iff_bijective.1 (by
        simpa only [natCast_zsmul] using zsmul_injective_of_isCoprime (G := Grp ds) (z := t)
          (Nat.isCoprime_iff_coprime.2 (by rw [Grp.card_eq]; exact htH)))
    have hK : Function.Injective fun x : Grp es => t • x := by
      simpa only [natCast_zsmul] using zsmul_injective_of_isCoprime (G := Grp es) (z := t)
        (Nat.isCoprime_iff_coprime.2 (by rw [Grp.card_eq]; exact htE))
    have hfix₂ := contract_comp_fixed φ ψ D hH hK hfix
    set χ := ψ.comp φ
    have hχ : Function.Surjective χ := hψ.comp hφ
    have hfib := card_fibre_eq hχ hcard₂
    have hc₂ : 1 ≤ c₂ := one_le_of_card hcard₂
    set a₂ := contract χ D
    have hdem : Demands c₂ k lam a₂ :=
      { bound := fun h => by
          have := abs_contract_le χ D h
          rwa [hfib] at this
        sq := by rw [hD.contract_sq χ, hfib 0, Nat.cast_sub hc₂, Nat.cast_one]
        corr := fun g hg => by rw [hD.contract_autocorr χ g hg, hfib]
        abs := hD.sum_abs_contract_le χ
        parity := hD.sum_abs_contract_parity χ }
    have hmm : (k : ℤ) ≤ ∑ h, maxMarked c₂ (a₂ h) := by
      rw [← hD.sum_marked χ]
      refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
      have := marked_le_card χ D h
      rw [hfib] at this
      exact_mod_cast this
    let a' : Grp es → ℤ := fun h => a₂ (h + ψ c₀)
    have hda : Demands c₂ k lam a' := hdem.translate (ψ c₀)
    have hma : (k : ℤ) ≤ ∑ h, maxMarked c₂ (a' h) := by
      rw [Fintype.sum_equiv (Equiv.addRight (ψ c₀)) (fun h => maxMarked c₂ (a' h))
        (fun u => maxMarked c₂ (a₂ u)) fun _ => rfl]
      exact hmm
    have hsa : ∑ h, a' h = s := by
      rw [← hsum, Fintype.sum_equiv (Equiv.addRight (ψ c₀)) (fun h => a' h) (fun u => a₂ u)
        fun _ => rfl, sum_contract, sum_contract]
    exact @false_of_cosetCheck (Grp es) _ _ (Grp.indexed es hes) _ _ _ _ _ hchk₂ a' hda hma
      hfix₂ hsa
  -- the sign of `Σ D`
  have hac : ∀ g, ∑ h, contract φ D₀ h * contract φ D₀ (h + g) =
      (if g = 0 then (k : ℤ) - lam else 0) + lam * c := by
    intro g
    by_cases hg : g = 0
    · subst hg
      simp only [add_zero, ite_true]
      rw [hD₀.contract_sq φ, card_fibre_eq hφ hcard, Nat.cast_sub hc1, Nat.cast_one]
      ring
    · rw [hD₀.contract_autocorr φ g hg, card_fibre_eq hφ hcard, ite_eq_right hg, zero_add]
  have hsq := sum_sq_of_autocorr hac
  have hv : ((ms.prod : ℕ) : ℤ) = c * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, hprod, Nat.cast_mul]
  have hss' : (∑ h, contract φ D₀ h) * (∑ h, contract φ D₀ h) = s * s := by
    rw [← sq, hsq, hss, hv]
    ring
  rcases mul_self_eq_mul_self_iff.1 hss' with h1 | h1
  · exact key D₀ hD₀ h1
  · refine key (fun x => -D₀ x) hD₀.neg ?_
    simp only [contract_neg, Finset.sum_neg_distrib, h1, neg_neg]

end SignedDifferenceSets
