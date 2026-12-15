module

public import SignedDifferenceSets.SliceLemma

/-!
# The ramified multiplier theorem R and R-fix (family G3, R77)

`G = ZMod p × V`, `p ∤ |V|`, `a : G → ℤ` with autocorrelation `n·[g = 0] + μ`, `p ∥ n`, `n ≠ 0`.

- S′ (`slice_congr_twist`): for `σ y = p^f y` on `V`,
  `|V| · ∑_y a_i (σ⁻¹ (y + g)) a_j y ≡ z_i z_j (mod p)`: in characteristic `p`,
  `ψ(a_i ∘ σ⁻¹) = ψ(a_i)^(p^f)` (Frobenius), so S-char's products still vanish.
- p-part (`p_dvd_cross`): for `t ≡ 1 (mod p)`, `t ≡ p^f` on `V`, summing S′ over the slices
  with `∑_j z_(j+i) z_j = n·[i = 0] + |V| μ` gives `p ∣ W(x)`, `W = a^(t) a^(−1) − μ`.
- R (`exists_multiplier_ram`): with `t ≡ q^f` on `G` and `q ∤ |G|` for the other primes
  `q ∣ n` (`pow_dvd_cross`), `n ∣ W`, and `exists_multiplier_of_autocorr'`'s tail
  (`exists_multiplier_of_dvd`) gives `a x = a (t x − g)`.
- R-fix (`exists_translate_slices_fixed`): if `∑ a` is prime to `|V|`, the translate along `V`
  whose contraction to `V` has centroid `0` has `g = 0` for every such `t`: each slice is fixed
  by `y ↦ t y`. The `ZMod p` part of `g` vanishes since a nonzero period would make the
  contraction to `ZMod p` constant, against `n ≠ 0`.
-/

@[expose] public section

open AddMonoidAlgebra

namespace SignedDifferenceSets

namespace Ramified

open _root_.SignedDifferenceSets.Witt _root_.SignedDifferenceSets.Slice

/-! ### S′: the slice lemma for a Frobenius twist -/

section Twist

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Fintype V]

omit hp in
/-- The character transform of the cross-correlation of slices of two functions. -/
theorem sum_cross_chiVal₂ {R : Type*} [CommRing R] (b a : ZMod p × V → ℤ)
    (ψ : Multiplicative V →* Rˣ) (i j : ZMod p) :
    ∑ g, ((∑ y, b (i, y + g) * a (j, y) : ℤ) : R) * chiVal ψ g =
      sliceSum b ψ i * sliceSumNeg a ψ j := by
  have e1 (g : V) : ((∑ y, b (i, y + g) * a (j, y) : ℤ) : R) * chiVal ψ g =
      ∑ y, (b (i, y + g) : R) * chiVal ψ (y + g) * ((a (j, y) : R) * chiVal ψ (-y)) := by
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [show chiVal ψ g = chiVal ψ (y + g) * chiVal ψ (-y) by
      rw [← chiVal_add]; congr 1; abel]
    push_cast
    ring
  simp only [e1]
  rw [Finset.sum_comm, sliceSum, sliceSumNeg, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.addLeft y) _ _ fun g => rfl

/-- Frobenius: `ψ(a_i ∘ σ⁻¹) = ψ(a_i)^(p^f)` in characteristic `p` for `σ y = p^f y`. -/
theorem sliceSum_twist {k : Type*} [Field k] [CharP k p] (a : ZMod p × V → ℤ)
    (ψ : Multiplicative V →* kˣ) (σ : V ≃+ V) {f : ℕ} (hσ : ∀ y, σ y = p ^ f • y)
    (i : ZMod p) :
    sliceSum (fun x => a (x.1, σ.symm x.2)) ψ i = sliceSum a ψ i ^ p ^ f := by
  rw [← iterateFrobenius_def (R := k) (p := p), sliceSum, sliceSum, map_sum]
  simp only [map_mul, map_intCast, iterateFrobenius_def]
  refine Fintype.sum_equiv σ.symm.toEquiv _ _ fun y => ?_
  simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [← chiVal_nsmul, ← hσ, AddEquiv.apply_symm_apply]

variable [DecidableEq V]

omit hp [DecidableEq V] in
/-- S for two functions over a field `k` with a primitive `|V|`-th root of unity, given that the
products `ψ(b_i) ψ̄(a_j)` vanish for `ψ ≠ 1`. -/
theorem slice_congr_two_of_field {k : Type*} [Field k] [CharP k p] {ζ : k}
    (hζ : IsPrimitiveRoot ζ (Fintype.card V)) (b a : ZMod p × V → ℤ) (i j : ZMod p)
    (hprod : ∀ χ : Multiplicative V →* kˣ, χ ≠ 1 → sliceSum b χ i * sliceSumNeg a χ j = 0)
    (hpV : ¬ (p : ℤ) ∣ Fintype.card V) (g : V) :
    (p : ℤ) ∣ Fintype.card V * ∑ y, b (i, y + g) * a (j, y) -
      (∑ y, b (i, y)) * ∑ y, a (j, y) := by
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  have : HasEnoughRootsOfUnity k (Fintype.card V) := ⟨⟨_, hζ⟩, rootsOfUnity.isCyclic _ _⟩
  have : HasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative V)) :=
    HasEnoughRootsOfUnity.of_dvd _
      (by simpa using Group.exponent_dvd_card (G := Multiplicative V))
  have : Fintype (Multiplicative V →* kˣ) := Fintype.ofFinite _
  set w : V → k := fun g' =>
    ((Fintype.card V * ∑ y, b (i, y + g') * a (j, y) - (∑ y, b (i, y)) * ∑ y, a (j, y) : ℤ) : k)
    with hw
  have hzero (χ : Multiplicative V →* kˣ) : ∑ y, w y * chiVal χ y = 0 := by
    have e := sum_cross_chiVal₂ b a χ i j
    simp only [hw, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rw [e]
    by_cases hχ : χ = 1
    · subst hχ
      simp only [sliceSum, sliceSumNeg, chiVal_one, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Int.cast_sum]
      ring
    · rw [hprod χ hχ, sum_chiVal_eq_zero hχ]
      ring
  have hinv := sum_dual_inversion (R := k) w g
  simp only [hzero, zero_mul, Finset.sum_const_zero] at hinv
  have hV : (Fintype.card V : k) ≠ 0 := by
    intro h
    exact hpV ((CharP.intCast_eq_zero_iff k p _).1 (by exact_mod_cast h))
  have hwg : w g = 0 := (mul_eq_zero.1 hinv.symm).resolve_left hV
  exact (CharP.intCast_eq_zero_iff k p _).1 hwg

/-- S′: `|V| · ∑_y a_i (σ⁻¹ (y + g)) a_j y ≡ z_i z_j (mod p)` for `σ y = p^f y`, `p ∥ n`,
`p ∤ |V|`. -/
theorem slice_congr_twist {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (hpV : ¬ (p : ℤ) ∣ Fintype.card V)
    (σ : V ≃+ V) {f : ℕ} (hσ : ∀ y, σ y = p ^ f • y) (i j : ZMod p) (g : V) :
    (p : ℤ) ∣ Fintype.card V * ∑ y, a (i, σ.symm (y + g)) * a (j, y) -
      (∑ y, a (i, y)) * ∑ y, a (j, y) := by
  have hcop : Nat.Coprime p (Fintype.card V) :=
    (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => hpV (Int.natCast_dvd_natCast.2 h)
  have hF : Nat.totient (Fintype.card V) ≠ 0 := (Nat.totient_pos.2 Fintype.card_pos).ne'
  have hdvd : Fintype.card V ∣ Nat.card (GaloisField p (Nat.totient (Fintype.card V))) - 1 := by
    rw [GaloisField.card p _ hF]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1 (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨ζ, hζ⟩ := Witt.exists_isPrimitiveRoot_of_dvd hdvd
  have h := slice_congr_two_of_field (k := GaloisField p (Nat.totient (Fintype.card V))) hζ
    (fun x => a (x.1, σ.symm x.2)) a i j (fun χ hχ => by
      rw [sliceSum_twist a χ σ hσ i]
      rcases mul_eq_zero.1 (sliceSum_mul_sliceSumNeg_eq_zero ha hpn hpn2 hχ i j) with h | h
      · rw [h, zero_pow (pow_ne_zero _ hp.out.ne_zero), zero_mul]
      · rw [h, mul_zero]) hpV g
  have hb : ∑ y, a (i, σ.symm y) = ∑ y, a (i, y) :=
    Fintype.sum_equiv σ.symm.toEquiv _ _ fun _ => rfl
  simpa only [hb] using h

end Twist

/-! ### The p-part of `W` -/

section PPart

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

omit hp [DecidableEq V] in
theorem sum_mul_sum_shift (A B : V → ℤ) :
    (∑ y, A y) * ∑ y, B y = ∑ g, ∑ y, B y * A (y + g) := by
  calc (∑ y, A y) * ∑ y, B y = ∑ y, B y * ∑ y', A y' := by rw [mul_comm, Finset.sum_mul]
    _ = ∑ y, ∑ g, B y * A (y + g) := Finset.sum_congr rfl fun y _ => by
          rw [Finset.mul_sum]
          exact (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun g => rfl).symm
    _ = ∑ g, ∑ y, B y * A (y + g) := Finset.sum_comm

/-- The contraction to `ZMod p`: `∑_j z_(j+i) z_j = n·[i = 0] + |V| μ`. -/
theorem sum_sliceTot_corr {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (i : ZMod p) :
    ∑ j, (∑ y, a (j + i, y)) * ∑ y, a (j, y) =
      (if i = 0 then n else 0) + Fintype.card V * μ := by
  rw [Finset.sum_congr rfl fun j _ => sum_mul_sum_shift (fun y => a (j + i, y))
    (fun y => a (j, y)), Finset.sum_comm]
  have hrow (g : V) : ∑ j, ∑ y, a (j, y) * a (j + i, y + g) =
      (if ((i, g) : ZMod p × V) = 0 then n else 0) + μ := by
    rw [← ha (i, g), Fintype.sum_prod_type]
    simp only [Prod.mk_add_mk]
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Prod.mk_eq_zero]
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

/-- The p-part: `p ∣ W(x)` for `σ = t` on `G` with `t ≡ 1` on `ZMod p` and `σV = p^f` on `V`. -/
theorem p_dvd_cross {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (hpV : ¬ (p : ℤ) ∣ Fintype.card V)
    (σ : ZMod p × V ≃+ ZMod p × V) (σV : V ≃+ V) {f : ℕ} (hσV : ∀ y, σV y = p ^ f • y)
    (hσ : ∀ j y, σ.symm (j, y) = (j, σV.symm y)) (x : ZMod p × V) :
    (p : ℤ) ∣ ∑ h, a (σ.symm (h + x)) * a h - μ := by
  obtain ⟨i, g⟩ := x
  have e : ∑ h, a (σ.symm (h + (i, g))) * a h =
      ∑ j, ∑ y, a (j + i, σV.symm (y + g)) * a (j, y) := by
    rw [Fintype.sum_prod_type]
    simp only [Prod.mk_add_mk, hσ]
  have hsum := Finset.dvd_sum fun j (_ : j ∈ Finset.univ) =>
    slice_congr_twist ha hpn hpn2 hpV σV hσV (j + i) j g
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sliceTot_corr ha i] at hsum
  have hpn' : (p : ℤ) ∣ (if i = 0 then n else 0) := by
    split_ifs
    · exact hpn
    · exact dvd_zero _
  have h2 : (p : ℤ) ∣ Fintype.card V * (∑ h, a (σ.symm (h + (i, g))) * a h - μ) := by
    have := dvd_add hsum hpn'
    rw [e]
    convert this using 1
    ring
  exact (Prime.dvd_or_dvd (Nat.prime_iff_prime_int.1 hp.out) h2).resolve_left hpV

/-- `n ∣ W(x)`: the p-part, and `pow_dvd_cross` for the other primes of `n`. -/
theorem dvd_cross_ram {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (hpV : ¬ (p : ℤ) ∣ Fintype.card V)
    (σ : ZMod p × V ≃+ ZMod p × V) (σV : V ≃+ V) {f : ℕ} (hσV : ∀ y, σV y = p ^ f • y)
    (hσ : ∀ j y, σ.symm (j, y) = (j, σV.symm y))
    (hqs : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ≠ p →
      ¬ (q : ℤ) ∣ Fintype.card (ZMod p × V) ∧ ∃ f : ℕ, ∀ x, σ x = q ^ f • x)
    (x : ZMod p × V) :
    n ∣ ∑ h, a (σ.symm (h + x)) * a h - μ := by
  rcases eq_or_ne (∑ h, a (σ.symm (h + x)) * a h - μ) 0 with hz | hz
  · rw [hz]
    exact dvd_zero n
  rw [← Int.natAbs_dvd_natAbs, ← Nat.factorization_prime_le_iff_dvd (Int.natAbs_ne_zero.2 hn0)
    (Int.natAbs_ne_zero.2 hz)]
  intro q hq
  by_cases hqn : q ∣ n.natAbs
  · have hqn' : (q : ℤ) ∣ n := Int.natCast_dvd.2 hqn
    by_cases hqp : q = p
    · subst hqp
      have h1 : n.natAbs.factorization q ≤ 1 := by
        by_contra hc
        push Not at hc
        apply hpn2
        have h := (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hn0)).2 hc
        have h' : ((q ^ 2 : ℕ) : ℤ) ∣ n := Int.natCast_dvd.2 h
        exact_mod_cast h'
      have h2 := Int.natAbs_dvd_natAbs.2 (p_dvd_cross ha hpn hpn2 hpV σ σV hσV hσ x)
      rw [Int.natAbs_natCast] at h2
      have h3 := (hq.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hz)).1 h2
      omega
    · obtain ⟨hqv, f', hf'⟩ := hqs q hq hqn' hqp
      have hE : (q : ℤ) ^ (n.natAbs.factorization q) ∣ n := by
        exact_mod_cast Int.natCast_dvd.2 (Nat.ordProj_dvd n.natAbs q)
      have h := Int.natAbs_dvd_natAbs.2 (pow_dvd_cross ha hq hE hqv σ hf' x)
      rw [Int.natAbs_pow, Int.natAbs_natCast] at h
      exact (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.2 hz)).1 h
  · rw [Nat.factorization_eq_zero_of_not_dvd hqn]
    exact Nat.zero_le _

end PPart

/-! ### `n ∣ W` gives a multiplier -/

section Multiplier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The tail of `exists_multiplier_of_autocorr'`: if `n ≠ 0` divides `W = a^(t) a^(−1) − μ G`
for `σ x = t x`, then `a x = a (t x − g)` for some `g`. -/
theorem exists_multiplier_of_dvd {a : G → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hn0 : n ≠ 0) {t : ℕ} (σ : G ≃+ G) (hσ : ∀ x, σ x = t • x)
    (hnw0 : ∀ g, n ∣ ∑ h, a (σ.symm (h + g)) * a h - μ) :
    ∃ g : G, ∀ x, a x = a (t • x - g) := by
  have ha' := autocorr_comp ha σ.symm
  obtain ⟨w, hw⟩ : ∃ w : G → ℤ, w = fun g => ∑ h, a (σ.symm (h + g)) * a h - μ := ⟨_, rfl⟩
  have hnw (g : G) : n ∣ w g := by
    rw [hw]
    exact hnw0 g
  have hnw' (g : G) : ∃ c, w g = n * c := hnw g
  choose u hu using hnw'
  have hs2 := sum_sq_of_autocorr ha
  obtain ⟨s, hs⟩ : ∃ s, ∑ x, a x = s := ⟨_, rfl⟩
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
  have hsq2 : ∑ y, w y * w y = n ^ 2 := by
    rw [ofFun_mul_ofFun_neg, ← Int.cast_pow, intCast_eq_ofFun] at hww
    have := congrFun (ofFun_injective hww) 0
    simpa using this
  have hsum : ∑ y, w y = n := by
    rw [ofFun_mul_univSum, univSum, intCast_mul_ofFun] at hwT
    have := congrFun (ofFun_injective hwT) 0
    simpa using this
  have hu2 : ∑ y, u y * u y = 1 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hn0) ?_
    calc n ^ 2 * ∑ y, u y * u y = ∑ y, w y * w y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [hu y]; ring
      _ = n ^ 2 * 1 := by rw [hsq2, mul_one]
  have hu1 : ∑ y, u y = 1 := by
    refine mul_left_cancel₀ hn0 ?_
    calc n * ∑ y, u y = ∑ y, w y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => (hu y).symm
      _ = n * 1 := by rw [hsum, mul_one]
  obtain ⟨g, hg⟩ := exists_eq_ite_of_sum_sq u hu2 hu1
  have hfin : ofFun w * ofFun a = (n : ℤ[G]) * ofFun fun x => a (σ.symm x) := by
    rw [hW]
    linear_combination (ofFun fun x => a (σ.symm x)) * e2 + (μ : ℤ[G]) * e3 - (μ : ℤ[G]) * e6
  have hwg : ofFun w = (n : ℤ[G]) * single g 1 := by
    rw [← ofFun_ite, intCast_mul_ofFun]
    congr 1
    funext y
    rw [hu y, hg y]
    simp
  rw [hwg, mul_assoc, single_mul_ofFun, intCast_mul_ofFun, intCast_mul_ofFun] at hfin
  refine ⟨g, fun x => ?_⟩
  have := congrFun (ofFun_injective hfin) (t • x)
  simp only [Int.cast_id, one_mul] at this
  have hx : σ.symm (t • x) = x := by rw [← hσ, AddEquiv.symm_apply_apply]
  rw [hx] at this
  exact (mul_left_cancel₀ hn0 this).symm

end Multiplier

/-! ### R on `ZMod p × V` -/

section R

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem nsmul_injective_of_coprime {G : Type*} [AddCommGroup G] [Fintype G] {t : ℕ}
    (ht : Nat.Coprime t (Fintype.card G)) : Function.Injective fun x : G => t • x := by
  simpa only [natCast_zsmul] using
    zsmul_injective_of_isCoprime (G := G) (z := t) (Nat.isCoprime_iff_coprime.2 ht)

/-- `x ↦ t x` as an automorphism, for `t` prime to `|G|`. -/
noncomputable def smulEquiv (G : Type*) [AddCommGroup G] [Fintype G] {t : ℕ}
    (ht : Nat.Coprime t (Fintype.card G)) : G ≃+ G :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun x : G => t • x) (smul_add t))
    (Finite.injective_iff_bijective.1 (nsmul_injective_of_coprime ht))

theorem smulEquiv_apply (G : Type*) [AddCommGroup G] [Fintype G] {t : ℕ}
    (ht : Nat.Coprime t (Fintype.card G)) (x : G) : smulEquiv G ht x = t • x := rfl

/-- R (the ramified multiplier theorem, `t ≡ 1 (mod p)`): `p ∥ n`, `p ∤ |V|`, `t` prime to
`|G|`, `t ≡ 1` on `ZMod p`, `t = p^f` on `V`, and for every other prime `q ∣ n`, `q ∤ |G|` and
`t = q^f` on `G`. Then `a x = a (t x − g)`. -/
theorem exists_multiplier_ram {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (hpV : ¬ (p : ℤ) ∣ Fintype.card V)
    {t : ℕ} (htv : Nat.Coprime t (Fintype.card (ZMod p × V))) (ht1 : (t : ZMod p) = 1)
    (htV : ∃ f : ℕ, ∀ y : V, t • y = p ^ f • y)
    (htq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ≠ p →
      ¬ (q : ℤ) ∣ Fintype.card (ZMod p × V) ∧ ∃ f : ℕ, ∀ x : ZMod p × V, t • x = q ^ f • x) :
    ∃ g : ZMod p × V, ∀ x, a x = a (t • x - g) := by
  obtain ⟨f, hf⟩ := htV
  have htV' : Nat.Coprime t (Fintype.card V) :=
    htv.coprime_dvd_right ⟨Fintype.card (ZMod p), by rw [Fintype.card_prod, mul_comm]⟩
  have hσ (j : ZMod p) (y : V) :
      (smulEquiv (ZMod p × V) htv).symm (j, y) = (j, (smulEquiv V htV').symm y) := by
    rw [AddEquiv.symm_apply_eq]
    refine Prod.ext ?_ ?_
    · simp [smulEquiv_apply, nsmul_eq_mul, ht1]
    · change y = t • (smulEquiv V htV').symm y
      rw [← smulEquiv_apply V htV', AddEquiv.apply_symm_apply]
  exact exists_multiplier_of_dvd ha hn0 _ (smulEquiv_apply _ htv)
    (dvd_cross_ram ha hn0 hpn hpn2 hpV _ _ (fun y => (smulEquiv_apply V htV' y).trans (hf y)) hσ
      fun q hq hqn hqp => (htq q hq hqn hqp).imp_right fun ⟨f', hf'⟩ =>
        ⟨f', fun x => (smulEquiv_apply _ htv x).trans (hf' x)⟩)

/-- R-fix: if `∑ a` is prime to `|V|`, one translate along `V` has every slice fixed by
`y ↦ t y` for every `t` of `exists_multiplier_ram`. -/
theorem exists_translate_slices_fixed {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ) (hn0 : n ≠ 0)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (hpV : ¬ (p : ℤ) ∣ Fintype.card V)
    (hsV : IsCoprime (∑ x, a x) (Fintype.card V : ℤ)) :
    ∃ c : V, ∀ t : ℕ, Nat.Coprime t (Fintype.card (ZMod p × V)) → (t : ZMod p) = 1 →
      (∃ f : ℕ, ∀ y : V, t • y = p ^ f • y) →
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ≠ p →
        ¬ (q : ℤ) ∣ Fintype.card (ZMod p × V) ∧ ∃ f : ℕ, ∀ x : ZMod p × V, t • x = q ^ f • x) →
      ∀ j y, a (j, t • y + c) = a (j, y + c) := by
  set s := ∑ x, a x with hs
  set Y : V → ℤ := fun y => ∑ j, a (j, y) with hY
  have hYs : ∑ y, Y y = s := by
    rw [hs, Fintype.sum_prod_type, Finset.sum_comm]
  have hsinj := zsmul_injective_of_isCoprime hsV
  obtain ⟨α, β, hαβ⟩ := hsV
  have hv (y : V) : (Fintype.card V : ℤ) • y = 0 := by rw [natCast_zsmul, card_nsmul_eq_zero]
  refine ⟨α • ∑ y, Y y • y, fun t htv ht1 htV htq j y => ?_⟩
  set c := α • ∑ y, Y y • y with hc
  have htV' : Nat.Coprime t (Fintype.card V) :=
    htv.coprime_dvd_right ⟨Fintype.card (ZMod p), by rw [Fintype.card_prod, mul_comm]⟩
  -- the translate `a'` along `V`
  set a' : ZMod p × V → ℤ := fun x => a (x.1, x.2 + c) with ha'_def
  have hfun : a' = fun x => a (x + ((0 : ZMod p), c)) :=
    funext fun x => congrArg a (Prod.ext (by simp) (by simp))
  have ha' : ∀ g, ∑ h, a' h * a' (h + g) = (if g = 0 then n else 0) + μ := by
    rw [hfun]
    exact autocorr_translate ha _
  obtain ⟨⟨g1, g2⟩, hg⟩ := exists_multiplier_ram ha' hn0 hpn hpn2 hpV htv ht1 htV htq
  have hg' (j : ZMod p) (y : V) : a (j, y + c) = a (j - g1, t • y - g2 + c) := by
    have hx : t • ((j, y) : ZMod p × V) - (g1, g2) = (j - g1, t • y - g2) :=
      Prod.ext (by simp [nsmul_eq_mul, ht1]) (by simp)
    have := hg (j, y)
    rw [hx] at this
    exact this
  -- the contraction to `V` and its centroid
  have hYt (y : V) : Y (y + c) = Y (t • y - g2 + c) := by
    simp only [hY]
    rw [Finset.sum_congr rfl fun j _ => hg' j y]
    exact Fintype.sum_equiv (Equiv.subRight g1) _ _ fun _ => rfl
  have hsum : ∑ y, Y (y + c) = s := by
    rw [← hYs]; exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)
  have hcen : ∑ y, Y (y + c) • y = 0 := by
    calc ∑ y, Y (y + c) • y = ∑ z, Y z • (z - c) :=
          Fintype.sum_equiv (Equiv.addRight c) _ _ (fun x => by simp)
      _ = ∑ z, Y z • z - s • c := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hYs]
      _ = 0 := by
          rw [sub_eq_zero, hc, smul_smul]
          calc ∑ z, Y z • z = (α * s + β * Fintype.card V) • ∑ z, Y z • z := by
                rw [hαβ, one_smul]
            _ = (s * α) • ∑ z, Y z • z := by
                rw [add_smul, mul_smul β, hv, smul_zero, add_zero, mul_comm]
  have hbij : Function.Bijective fun x : V => t • x :=
    Finite.injective_iff_bijective.1 (nsmul_injective_of_coprime htV')
  have hsg : s • g2 = s • (0 : V) := by
    rw [smul_zero]
    calc s • g2 = ∑ z, Y (z - g2 + c) • z - ∑ z, Y (z + c) • z := by
          rw [hcen, sub_zero]
          calc s • g2 = ∑ z, Y (z + c) • (z + g2) := by
                simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hsum, hcen,
                  zero_add]
            _ = ∑ z, Y (z - g2 + c) • z :=
                Fintype.sum_equiv (Equiv.addRight g2) _ _ (fun z => by simp)
      _ = ∑ x, Y (t • x - g2 + c) • (t • x) - ∑ z, Y (z + c) • z := by
          rw [hbij.sum_comp (fun z => Y (z - g2 + c) • z)]
      _ = t • ∑ x, Y (x + c) • x - ∑ z, Y (z + c) • z := by
          rw [Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hYt x, smul_comm]
      _ = 0 := by rw [hcen, smul_zero, sub_zero]
  have hg20 : g2 = 0 := hsinj hsg
  subst hg20
  -- the contraction to `ZMod p` forces `g1 = 0`
  set Z : ZMod p → ℤ := fun j => ∑ y, a (j, y + c) with hZ
  have hZt (j : ZMod p) : Z j = Z (j - g1) := by
    simp only [hZ]
    rw [Finset.sum_congr rfl fun y _ => hg' j y]
    simp only [sub_zero]
    exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl
  have hg10 : g1 = 0 := by
    by_contra hg1
    have hiter (j : ZMod p) : ∀ m : ℕ, Z j = Z (j - m • g1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [ih, hZt, succ_nsmul, sub_add_eq_sub_sub]
    have hconst (j : ZMod p) : Z j = Z 0 := by
      have e : ((j / g1).val • g1 : ZMod p) = j := by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ hg1]
      rw [hiter j (j / g1).val, e, sub_self]
    have hc2 (i : ZMod p) : ∑ j, Z (j + i) * Z j = ∑ _j : ZMod p, Z 0 * Z 0 :=
      Finset.sum_congr rfl fun j _ => by rw [hconst (j + i), hconst j]
    have h0 := sum_sliceTot_corr ha' 0
    have h1 := sum_sliceTot_corr ha' 1
    change ∑ j, Z (j + 0) * Z j = _ at h0
    change ∑ j, Z (j + 1) * Z j = _ at h1
    rw [hc2, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h0
    rw [hc2, ite_eq_right_of_eq_false _ _ (eq_false (one_ne_zero : (1 : ZMod p) ≠ 0))] at h1
    exact hn0 (by linarith)
  subst hg10
  have := hg' j y
  rw [sub_zero, sub_zero] at this
  exact this.symm

end R

end Ramified

end SignedDifferenceSets
