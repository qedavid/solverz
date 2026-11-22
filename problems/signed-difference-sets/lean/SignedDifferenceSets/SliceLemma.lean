module

public import SignedDifferenceSets.MultiplierWitt

/-!
# The slice lemma S (family G3, R77)

`G = ZMod p × V` with `p ∤ |V|`, `a : G → ℤ` with autocorrelation `n·[g = 0] + μ` and `p ∥ n`.
The slices `a_j = a (j, ·)` with sums `z_j` satisfy
`|V| · ∑_y a_i (y + g) a_j y ≡ z_i z_j (mod p)` for all `i, j, g` (`slice_congr`).

Proof (R77, Finding 1). For a character `ψ ≠ 1` of `V` into a field `k` of characteristic `p`,
the slice sums `A_j = ψ(a_j)`, `B_j = ψ̄(a_j)` have correlation `n·[i = 0] = 0`
(`sum_sliceSum_mul_sliceSumNeg`). In `k[ZMod p]`, `B^p = (∑ B)^p`, so `∑ B ≠ 0` forces `A = 0`
(`eq_zero_of_corr_eq_zero`), and symmetrically. `∑ A = ∑ B = 0` would give `p² ∣ n` through
the Teichmüller lift to `𝕎 k` (`not_sum_eq_zero_and`). Fourier inversion over `V` finishes.
-/

@[expose] public section

open AddMonoidAlgebra

namespace SignedDifferenceSets

namespace Slice

open _root_.SignedDifferenceSets.Witt

/-! ### The local step in `k[ZMod p]` -/

section Local

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p]

omit [CharP k p] in
theorem sum_single_zero {ι : Type*} (s : Finset ι) (c : ι → k) :
    ∑ i ∈ s, single (0 : ZMod p) (c i) = single 0 (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, single_add]

/-- In `k[ZMod p]` (characteristic `p`): if `∑_j A (j + i) B j = 0` for every `i` and
`∑ B ≠ 0`, then `A = 0`. -/
theorem eq_zero_of_corr_eq_zero (A B : ZMod p → k) (h : ∀ i, ∑ j, A (j + i) * B j = 0)
    (hB : ∑ j, B j ≠ 0) : A = 0 := by
  have hinj : Function.Injective (algebraMap k k[ZMod p]) := fun r s hrs => by
    have e := congrArg (fun x : k[ZMod p] => x.coeff 0) hrs
    simpa [AddMonoidAlgebra.coe_algebraMap, coeff_single] using e
  have : CharP k[ZMod p] p := charP_of_injective_algebraMap hinj p
  have h0 : ofFun A * ofFun (fun x => B (-x)) = 0 := by
    rw [ofFun_mul_ofFun_neg]
    simp only [h]
    simp [ofFun]
  have hpow : ofFun (fun x => B (-x)) ^ p = single (0 : ZMod p) ((∑ j, B j) ^ p) := by
    rw [ofFun, sum_pow_char, sum_pow_char]
    simp only [single_pow, ZMod.natCast_self, zero_mul, nsmul_eq_mul]
    rw [sum_single_zero]
    congr 1
    exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun x => rfl
  have h1 : ofFun A * single (0 : ZMod p) ((∑ j, B j) ^ p) = 0 := by
    rw [← hpow, ← mul_pow_sub_one hp.out.ne_zero, ← mul_assoc, h0, zero_mul]
  funext x
  have e := congrArg (fun y : k[ZMod p] => y.coeff x) h1
  simp only [coeff_mul_single_zero, coeff_ofFun] at e
  simpa [pow_ne_zero p hB] using e

end Local

/-! ### Slice character sums -/

section Sums

variable {p : ℕ} [NeZero p] {V : Type*} [AddCommGroup V] [Fintype V] {R : Type*} [CommRing R]

/-- `ψ(a_j) = ∑_y a (j, y) ψ(y)`. -/
def sliceSum (a : ZMod p × V → ℤ) (ψ : Multiplicative V →* Rˣ) (j : ZMod p) : R :=
  ∑ y, (a (j, y) : R) * chiVal ψ y

/-- `ψ̄(a_j) = ∑_y a (j, y) ψ(−y)`. -/
def sliceSumNeg (a : ZMod p × V → ℤ) (ψ : Multiplicative V →* Rˣ) (j : ZMod p) : R :=
  ∑ y, (a (j, y) : R) * chiVal ψ (-y)

omit [NeZero p] in
/-- The character transform of a slice cross-correlation is `ψ(a_i) ψ̄(a_j)`. -/
theorem sum_cross_chiVal (a : ZMod p × V → ℤ) (ψ : Multiplicative V →* Rˣ) (i j : ZMod p) :
    ∑ g, ((∑ y, a (i, y + g) * a (j, y) : ℤ) : R) * chiVal ψ g =
      sliceSum a ψ i * sliceSumNeg a ψ j := by
  have e1 (g : V) : ((∑ y, a (i, y + g) * a (j, y) : ℤ) : R) * chiVal ψ g =
      ∑ y, (a (i, y + g) : R) * chiVal ψ (y + g) * ((a (j, y) : R) * chiVal ψ (-y)) := by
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

variable [DecidableEq V]

/-- The slice correlation of the character sums: `∑_j ψ(a_(j+i)) ψ̄(a_j) = n·[i = 0]`. -/
theorem sum_sliceSum_mul_sliceSumNeg [IsDomain R] {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    {ψ : Multiplicative V →* Rˣ} (hψ : ψ ≠ 1) (i : ZMod p) :
    ∑ j, sliceSum a ψ (j + i) * sliceSumNeg a ψ j = if i = 0 then (n : R) else 0 := by
  simp only [← sum_cross_chiVal]
  rw [Finset.sum_comm]
  have hrow (g : V) : ∑ j, ((∑ y, a (j + i, y + g) * a (j, y) : ℤ) : R) =
      (((if ((i, g) : ZMod p × V) = 0 then n else 0) + μ : ℤ) : R) := by
    rw [← ha (i, g), ← Int.cast_sum, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Prod.mk_add_mk, mul_comm]
  simp only [← Finset.sum_mul, hrow, Int.cast_add, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_chiVal_eq_zero hψ, mul_zero, add_zero, Prod.mk_eq_zero]
  by_cases hi : i = 0
  · simp [hi, chiVal_zero]
  · simp [hi]

end Sums

/-! ### Exclusivity mod `p²` -/

section Exclusive

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] {V : Type*} [AddCommGroup V]

/-- The Teichmüller lift of a character into `k`. -/
noncomputable def liftChar (ψ : Multiplicative V →* kˣ) : Multiplicative V →* (WittVector p k)ˣ :=
  (Units.map (WittVector.teichmuller p : k →* WittVector p k)).comp ψ

theorem chiVal_liftChar (ψ : Multiplicative V →* kˣ) (y : V) :
    chiVal (liftChar (p := p) ψ) y = WittVector.teichmuller p (chiVal ψ y) := rfl

theorem liftChar_ne_one {ψ : Multiplicative V →* kˣ} (hψ : ψ ≠ 1) : liftChar (p := p) ψ ≠ 1 := by
  intro h1
  refine hψ (MonoidHom.ext fun x => Units.ext ?_)
  have e := congrArg (fun χ => chiVal χ (Multiplicative.toAdd x)) h1
  simp only [chiVal_liftChar, chiVal_one] at e
  have e' := teichmuller_injective (p := p) (e.trans (map_one _).symm)
  simpa [chiVal] using e'

theorem constantCoeff_teichmuller (r : k) :
    WittVector.constantCoeff (WittVector.teichmuller p r) = r := by
  rw [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

variable [CharP k p] [PerfectRing k p]

theorem p_dvd_of_constantCoeff_eq_zero {x : WittVector p k}
    (hx : WittVector.constantCoeff x = 0) : (p : WittVector p k) ∣ x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact dvd_zero _
  obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x hx0
  rcases m with _ | m
  · exfalso
    rw [pow_zero, one_mul] at hx
    exact (b.isUnit.map WittVector.constantCoeff).ne_zero hx
  · exact Dvd.dvd.mul_right (dvd_pow_self _ m.succ_ne_zero) _

variable [Fintype V]

omit [CharP k p] [PerfectRing k p] in
theorem constantCoeff_sliceSum (a : ZMod p × V → ℤ) (ψ : Multiplicative V →* kˣ) (j : ZMod p) :
    WittVector.constantCoeff (sliceSum a (liftChar (p := p) ψ) j) = sliceSum a ψ j := by
  simp only [sliceSum, map_sum, map_mul, map_intCast, chiVal_liftChar, constantCoeff_teichmuller]

omit [CharP k p] [PerfectRing k p] in
theorem constantCoeff_sliceSumNeg (a : ZMod p × V → ℤ) (ψ : Multiplicative V →* kˣ)
    (j : ZMod p) :
    WittVector.constantCoeff (sliceSumNeg a (liftChar (p := p) ψ) j) = sliceSumNeg a ψ j := by
  simp only [sliceSumNeg, map_sum, map_mul, map_intCast, chiVal_liftChar,
    constantCoeff_teichmuller]

/-- `(∑_j A_j)(∑_j B_j) = ∑_i ∑_j A_(j+i) B_j`. -/
theorem sum_mul_sum_eq_sum_corr {R : Type*} [CommRing R] (A B : ZMod p → R) :
    (∑ j, A j) * (∑ j, B j) = ∑ i, ∑ j, A (j + i) * B j := by
  rw [Finset.sum_mul_sum, Finset.sum_comm, eq_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  exact Fintype.sum_equiv (Equiv.addLeft l) _ _ fun i => rfl

variable [DecidableEq V]

/-- `p² ∤ n`: the sums of `ψ(a_j)` and of `ψ̄(a_j)` do not both vanish. -/
theorem not_sum_eq_zero_and {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) {ψ : Multiplicative V →* kˣ} (hψ : ψ ≠ 1) :
    ¬ (∑ j, sliceSum a ψ j = 0 ∧ ∑ j, sliceSumNeg a ψ j = 0) := by
  rintro ⟨h1, h2⟩
  have hW : (∑ j, sliceSum a (liftChar (p := p) ψ) j) *
      (∑ j, sliceSumNeg a (liftChar (p := p) ψ) j) = (n : WittVector p k) := by
    rw [sum_mul_sum_eq_sum_corr]
    simp only [sum_sliceSum_mul_sliceSumNeg ha (liftChar_ne_one hψ)]
    simp
  have d1 : (p : WittVector p k) ∣ ∑ j, sliceSum a (liftChar (p := p) ψ) j :=
    p_dvd_of_constantCoeff_eq_zero (by rw [map_sum]; simp only [constantCoeff_sliceSum]; exact h1)
  have d2 : (p : WittVector p k) ∣ ∑ j, sliceSumNeg a (liftChar (p := p) ψ) j :=
    p_dvd_of_constantCoeff_eq_zero (by
      rw [map_sum]; simp only [constantCoeff_sliceSumNeg]; exact h2)
  have d := mul_dvd_mul d1 d2
  rw [hW, ← pow_two] at d
  exact hpn2 (prime_pow_dvd_of_dvd_intCast d)

/-- S-char: for `ψ ≠ 1`, every product `ψ(a_i) ψ̄(a_j)` vanishes in `k`. -/
theorem sliceSum_mul_sliceSumNeg_eq_zero {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) {ψ : Multiplicative V →* kˣ} (hψ : ψ ≠ 1)
    (i j : ZMod p) : sliceSum a ψ i * sliceSumNeg a ψ j = 0 := by
  have hn : (n : k) = 0 := (CharP.intCast_eq_zero_iff k p n).2 hpn
  have hc (i : ZMod p) : ∑ j, sliceSum a ψ (j + i) * sliceSumNeg a ψ j = 0 := by
    rw [sum_sliceSum_mul_sliceSumNeg ha hψ, hn, ite_self]
  have hc' (i : ZMod p) : ∑ j, sliceSumNeg a ψ (j + i) * sliceSum a ψ j = 0 := by
    rw [← hc (-i)]
    refine Fintype.sum_equiv (Equiv.addRight i) _ _ fun j => ?_
    simp only [Equiv.coe_addRight, add_neg_cancel_right]
    ring
  by_cases hB : ∑ j, sliceSumNeg a ψ j = 0
  · have hA : ∑ j, sliceSum a ψ j ≠ 0 := fun hA => not_sum_eq_zero_and ha hpn2 hψ ⟨hA, hB⟩
    have := eq_zero_of_corr_eq_zero _ _ hc' hA
    rw [show sliceSumNeg a ψ j = 0 from congrFun this j, mul_zero]
  · have := eq_zero_of_corr_eq_zero _ _ hc hB
    rw [show sliceSum a ψ i = 0 from congrFun this i, zero_mul]

end Exclusive

/-! ### Fourier inversion: the slice lemma -/

section Inversion

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

/-- S over a perfect field `k` with a primitive `|V|`-th root of unity. -/
theorem slice_congr_of_field {k : Type*} [Field k] [CharP k p] [PerfectRing k p] {ζ : k}
    (hζ : IsPrimitiveRoot ζ (Fintype.card V)) {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (hpV : ¬ (p : ℤ) ∣ Fintype.card V)
    (i j : ZMod p) (g : V) :
    (p : ℤ) ∣ Fintype.card V * ∑ y, a (i, y + g) * a (j, y) -
      (∑ y, a (i, y)) * ∑ y, a (j, y) := by
  have : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  have : HasEnoughRootsOfUnity k (Fintype.card V) := ⟨⟨_, hζ⟩, rootsOfUnity.isCyclic _ _⟩
  have : HasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative V)) :=
    HasEnoughRootsOfUnity.of_dvd _
      (by simpa using Group.exponent_dvd_card (G := Multiplicative V))
  have : Fintype (Multiplicative V →* kˣ) := Fintype.ofFinite _
  set w : V → k := fun g' =>
    ((Fintype.card V * ∑ y, a (i, y + g') * a (j, y) - (∑ y, a (i, y)) * ∑ y, a (j, y) : ℤ) : k)
    with hw
  have hzero (χ : Multiplicative V →* kˣ) : ∑ y, w y * chiVal χ y = 0 := by
    have e := sum_cross_chiVal a χ i j
    simp only [hw, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    rw [e]
    by_cases hχ : χ = 1
    · subst hχ
      simp only [sliceSum, sliceSumNeg, chiVal_one, mul_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Int.cast_sum]
      ring
    · rw [sliceSum_mul_sliceSumNeg_eq_zero ha hpn hpn2 hχ, sum_chiVal_eq_zero hχ]
      ring
  have hinv := sum_dual_inversion (R := k) w g
  simp only [hzero, zero_mul, Finset.sum_const_zero] at hinv
  have hV : (Fintype.card V : k) ≠ 0 := by
    intro h
    exact hpV ((CharP.intCast_eq_zero_iff k p _).1 (by exact_mod_cast h))
  have hwg : w g = 0 := (mul_eq_zero.1 hinv.symm).resolve_left hV
  exact (CharP.intCast_eq_zero_iff k p _).1 hwg

/-- S (the slice lemma): `|V| · ∑_y a_i (y + g) a_j y ≡ z_i z_j (mod p)` when `p ∥ n` and
`p ∤ |V|`. -/
theorem slice_congr {a : ZMod p × V → ℤ} {n μ : ℤ}
    (ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then n else 0) + μ)
    (hpn : (p : ℤ) ∣ n) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ n) (hpV : ¬ (p : ℤ) ∣ Fintype.card V)
    (i j : ZMod p) (g : V) :
    (p : ℤ) ∣ Fintype.card V * ∑ y, a (i, y + g) * a (j, y) -
      (∑ y, a (i, y)) * ∑ y, a (j, y) := by
  have hcop : Nat.Coprime p (Fintype.card V) :=
    (Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => hpV (Int.natCast_dvd_natCast.2 h)
  have hF : Nat.totient (Fintype.card V) ≠ 0 := (Nat.totient_pos.2 Fintype.card_pos).ne'
  have hdvd : Fintype.card V ∣ Nat.card (GaloisField p (Nat.totient (Fintype.card V))) - 1 := by
    rw [GaloisField.card p _ hF]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1 (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨ζ, hζ⟩ := Witt.exists_isPrimitiveRoot_of_dvd hdvd
  exact slice_congr_of_field (k := GaloisField p (Nat.totient (Fintype.card V))) hζ ha hpn hpn2
    hpV i j g

end Inversion

end Slice

end SignedDifferenceSets
