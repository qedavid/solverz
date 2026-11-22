module

public import SignedDifferenceSets.SliceLemma
public import SignedDifferenceSets.Iso
public import SignedDifferenceSets.Contraction

/-!
# The closed-form rule P of family G3 (R77)

Every finite abelian `G` of order `p·m` with `p ∤ m` is `ZMod p × V` with `|V| = m`
(`exists_addEquiv_zmod_prod`, `V` the elements killed by `m`). Rule P
(`not_hasSDS_of_large_prime`): `p ∥ n`, `m ≥ 3` and `p ≥ m + 2` leave no SDS. By S at
`i = j`, `c_j(g) ≡ k_j (mod p)` for each slice; `|c_j(g)| ≤ k_j ≤ m < p` gives
`c_j(g) ∈ {k_j, k_j − p}`; `n ≠ 0` gives a slice `j` and `g₀ ≠ 0` with `c_j(g₀) = k_j − p`; its
period group `H` has `|H| ∣ k_j − c_j(g₀) = p` and `|H| ∣ m`, so `H = 0`, and then
`z_j² = ∑_g c_j(g) = m k_j − (m − 1) p < 0`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace Slice

/-! ### `G ≃+ ZMod p × V` -/

section Decomp

variable {G : Type*} [AddCommGroup G]

/-- The elements of `G` killed by `m`. -/
def killedBy (G : Type*) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := {x | m • x = 0}
  add_mem' {a b} ha hb := by
    change m • a = 0 at ha
    change m • b = 0 at hb
    change m • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  zero_mem' := nsmul_zero m
  neg_mem' {a} ha := by
    change m • a = 0 at ha
    change m • -a = 0
    rw [smul_neg, ha, neg_zero]

theorem mem_killedBy {m : ℕ} {x : G} : x ∈ killedBy G m ↔ m • x = 0 := Iff.rfl

/-- A finite abelian group of order `p·m`, `p` prime, `p ∤ m`, is `ZMod p × V` with `|V| = m`. -/
theorem exists_addEquiv_zmod_prod [Finite G] {p m : ℕ} [hp : Fact p.Prime]
    (hcard : Nat.card G = p * m) (hpm : ¬ p ∣ m) :
    Nonempty (ZMod p × killedBy G m ≃+ G) ∧ Nat.card (killedBy G m) = m := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set S := killedBy G m
  set T := killedBy G p
  obtain ⟨α, β, hαβ⟩ : IsCoprime (p : ℤ) (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 hpm
  have hkill (x : G) : ((p : ℤ) * m) • x = 0 := by
    rw [← Nat.cast_mul, ← hcard, natCast_zsmul, Nat.card_eq_fintype_card, card_nsmul_eq_zero]
  have hsplit (x : G) : x = (α * p) • x + (β * m) • x := by
    rw [← add_zsmul, hαβ, one_zsmul]
  have hS (x : G) : (α * p) • x ∈ S := by
    rw [mem_killedBy, ← natCast_zsmul, smul_smul,
      show (m : ℤ) * (α * p) = α * (p * m) by ring, ← smul_smul, hkill, smul_zero]
  have hT (x : G) : (β * m) • x ∈ T := by
    rw [mem_killedBy, ← natCast_zsmul, smul_smul,
      show (p : ℤ) * (β * m) = β * (p * m) by ring, ← smul_smul, hkill, smul_zero]
  have hpG : p ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hcard]
    exact dvd_mul_right p m
  obtain ⟨x₀, hx₀⟩ := exists_prime_addOrderOf_dvd_card p hpG
  let f : ZMod p →+ G := ZMod.lift p ⟨zmultiplesHom G x₀, by
    simp only [zmultiplesHom_apply, natCast_zsmul]
    rw [← hx₀]
    exact addOrderOf_nsmul_eq_zero x₀⟩
  have hfinj (c : ZMod p) (hc : f c = 0) : c = 0 := by
    rw [← ZMod.intCast_zmod_cast c] at hc ⊢
    rw [ZMod.lift_coe] at hc
    simp only [zmultiplesHom_apply] at hc
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := addOrderOf_dvd_iff_zsmul_eq_zero.2 hc
    rwa [hx₀] at h
  let Φ : ZMod p × S →+ G := f.coprod S.subtype
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun ⟨c, s⟩ h => ?_
    simp only [Φ, AddMonoidHom.coprod_apply, AddSubgroup.coe_subtype] at h
    have hfc : f (m • c) = 0 := by
      rw [map_nsmul, eq_neg_of_add_eq_zero_left h, smul_neg, mem_killedBy.1 s.2, neg_zero]
    have hmc := hfinj _ hfc
    rw [nsmul_eq_mul] at hmc
    have hm0 : (m : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hpm
    have hc : c = 0 := (mul_eq_zero.1 hmc).resolve_left hm0
    subst hc
    rw [map_zero, zero_add] at h
    exact Prod.ext rfl (Subtype.ext h)
  have hle1 : p * Nat.card S ≤ p * m := by
    rw [← hcard, ← Nat.card_zmod p, ← Nat.card_prod]
    exact Nat.card_le_card_of_injective Φ hinj
  -- `|T| ≤ p`: `T` is an `F_p`-space whose order divides `p m`
  have : Module (ZMod p) T :=
    AddCommGroup.zmodModule fun x => Subtype.ext (by simpa using mem_killedBy.1 x.2)
  have hTcard : Fintype.card T = p ^ Module.finrank (ZMod p) T := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := T), ZMod.card]
  have hTdvd : Fintype.card T ∣ p * m := by
    rw [← Nat.card_eq_fintype_card, ← hcard]
    exact AddSubgroup.card_addSubgroup_dvd_card T
  have hTle : Fintype.card T ≤ p := by
    rw [hTcard] at hTdvd ⊢
    by_contra hlt
    have h2 : 2 ≤ Module.finrank (ZMod p) T := by
      by_contra h
      apply hlt
      calc p ^ Module.finrank (ZMod p) T ≤ p ^ 1 := Nat.pow_le_pow_right hp.out.pos (by omega)
        _ = p := pow_one p
    have : p * p ∣ p * m := by
      rw [← pow_two]
      exact (pow_dvd_pow p h2).trans hTdvd
    exact hpm (Nat.dvd_of_mul_dvd_mul_left hp.out.pos this)
  let Ψ : G → T × S := fun x => (⟨(β * m) • x, hT x⟩, ⟨(α * p) • x, hS x⟩)
  have hΨ : Function.Injective Ψ := by
    intro x y hxy
    simp only [Ψ, Prod.mk.injEq, Subtype.mk.injEq] at hxy
    rw [hsplit x, hsplit y, hxy.1, hxy.2]
  have hle2 : p * m ≤ p * Nat.card S := by
    rw [← hcard]
    refine (Nat.card_le_card_of_injective Ψ hΨ).trans ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := T)]
    exact Nat.mul_le_mul_right _ hTle
  have hSm : Nat.card S = m :=
    le_antisymm (Nat.le_of_mul_le_mul_left hle1 hp.out.pos)
      (Nat.le_of_mul_le_mul_left hle2 hp.out.pos)
  have hbij : Function.Bijective Φ := hinj.bijective_of_nat_card_le (by
    rw [Nat.card_prod, Nat.card_zmod, hSm, hcard])
  exact ⟨⟨AddEquiv.ofBijective Φ hbij⟩, hSm⟩

end Decomp

/-! ### Rule P on `ZMod p × V` -/

section Rule

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- An `H`-invariant integer function has sum divisible by `|H|`. -/
theorem card_dvd_sum_of_invariant (H : AddSubgroup V) (f : V → ℤ)
    (hf : ∀ y, ∀ h ∈ H, f (y + h) = f y) : (Nat.card H : ℤ) ∣ ∑ y, f y := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun y => (QuotientAddGroup.mk y : V ⧸ H)) f]
  refine Finset.dvd_sum fun q _ => ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have key (y : V) : (QuotientAddGroup.mk y : V ⧸ H) = QuotientAddGroup.mk x ↔ -x + y ∈ H := by
    rw [eq_comm, QuotientAddGroup.eq]
  have hfib : ∀ y ∈ Finset.univ.filter
      (fun y => (QuotientAddGroup.mk y : V ⧸ H) = QuotientAddGroup.mk x), f y = f x := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, key] at hy
    have e := hf x _ hy
    rwa [add_neg_cancel_left] at e
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  refine Dvd.dvd.mul_right ?_ _
  rw [Nat.card_eq_fintype_card, Int.natCast_dvd_natCast]
  let e : (Finset.univ.filter
      (fun y => (QuotientAddGroup.mk y : V ⧸ H) = QuotientAddGroup.mk x)) ≃ H :=
    { toFun := fun y => ⟨-x + y.1, (key y.1).1 (Finset.mem_filter.1 y.2).2⟩
      invFun := fun h => ⟨x + h.1, by simp [key]⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun h => Subtype.ext (by simp) }
  rw [Finset.card_eq_of_equiv_fintype e]

/-- The period group of `b : V → ℤ`. -/
def period (b : V → ℤ) : AddSubgroup V where
  carrier := {g | ∀ y, b (y + g) = b y}
  add_mem' {g h} hg hh y := by
    change ∀ y, b (y + g) = b y at hg
    change ∀ y, b (y + h) = b y at hh
    change b (y + (g + h)) = b y
    rw [← add_assoc, hh, hg]
  zero_mem' y := by simp
  neg_mem' {g} hg y := by
    change ∀ y, b (y + g) = b y at hg
    change b (y + -g) = b y
    rw [← hg (y + -g), neg_add_cancel_right]

variable {p : ℕ} [hp : Fact p.Prime]

theorem sq_le_one_of_sign (s : SignType) : (s : ℤ) * s ≤ 1 := by
  cases s <;> simp

theorem abs_mul_le_of_sign (s t : SignType) : |(t : ℤ) * s| ≤ (s : ℤ) * s := by
  cases s <;> cases t <;> simp

/-- Rule P on `ZMod p × V`. -/
theorem false_of_large_prime {k : ℕ} {lam : ℤ} {D : ZMod p × V → SignType}
    (hD : IsSDS k lam D) (hpn : (p : ℤ) ∣ k - lam) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ k - lam)
    (hpV : ¬ p ∣ Fintype.card V) (hm : 3 ≤ Fintype.card V)
    (hlarge : Fintype.card V + 2 ≤ p) : False := by
  classical
  set m := Fintype.card V with hm_def
  set a : ZMod p × V → ℤ := fun x => (D x : ℤ) with ha_def
  have ha : ∀ g, ∑ h, a h * a (h + g) = (if g = 0 then ((k : ℤ) - lam) else 0) + lam :=
    hD.autocorr
  have hpV' : ¬ (p : ℤ) ∣ (m : ℤ) := fun h => hpV (Int.natCast_dvd_natCast.1 h)
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  set c : ZMod p → V → ℤ := fun j g => ∑ y, a (j, y + g) * a (j, y) with hc_def
  set kk : ZMod p → ℤ := fun j => ∑ y, a (j, y) * a (j, y) with hkk_def
  set z : ZMod p → ℤ := fun j => ∑ y, a (j, y) with hz_def
  have hc0 (j : ZMod p) : c j 0 = kk j := by simp [hc_def, hkk_def]
  have hS (j : ZMod p) (g : V) : (p : ℤ) ∣ m * c j g - z j * z j :=
    slice_congr ha hpn hpn2 hpV' j j g
  have hcong (j : ZMod p) (g : V) : (p : ℤ) ∣ c j g - kk j := by
    have e : (m : ℤ) * (c j g - kk j) = (m * c j g - z j * z j) - (m * c j 0 - z j * z j) := by
      rw [hc0]; ring
    have h := dvd_sub (hS j g) (hS j 0)
    rw [← e] at h
    exact (hprime.dvd_or_dvd h).resolve_left hpV'
  have habs (j : ZMod p) (g : V) : |c j g| ≤ kk j :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun y _ => abs_mul_le_of_sign (D (j, y)) (D (j, y + g)))
  have hkm (j : ZMod p) : kk j ≤ m := by
    have := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => sq_le_one_of_sign (D (j, y))
    simpa [hkk_def, hm_def] using this
  have hdich (j : ZMod p) (g : V) : c j g = kk j ∨ c j g = kk j - p := by
    obtain ⟨t, ht⟩ := hcong j g
    have h1 := abs_le.1 (habs j g)
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have hpm : (m : ℤ) + 2 ≤ p := by exact_mod_cast hlarge
    have hkm' := hkm j
    have ht0 : t ≤ 0 := by nlinarith
    have ht1 : -1 ≤ t := by nlinarith
    rcases (show t = 0 ∨ t = -1 by omega) with rfl | rfl
    · left; linarith
    · right; linarith
  have hsumc (g : V) (hg : g ≠ 0) : ∑ j, c j g = lam := by
    have h := hD.2 ((0 : ZMod p), g) (by simp [hg])
    rw [Fintype.sum_prod_type] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [ha_def, Prod.mk_add_mk, add_zero]
    ring
  have hsumk : ∑ j, kk j = k := by
    have h := ha 0
    simp only [↓reduceIte, sub_add_cancel] at h
    rw [Fintype.sum_prod_type] at h
    rw [← h]
    simp [hkk_def]
  -- a slice and a shift with a defect
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : V)
  obtain ⟨j, hj⟩ : ∃ j, c j g₀ ≠ kk j := by
    by_contra h
    push Not at h
    have e : lam = k := by rw [← hsumc g₀ hg₀, ← hsumk]; exact Finset.sum_congr rfl fun j _ => h j
    exact hpn2 (by rw [e, sub_self]; exact dvd_zero _)
  have hjp : c j g₀ = kk j - p := (hdich j g₀).resolve_left hj
  -- its period group is trivial
  set H := period (fun y => a (j, y)) with hH
  have hmemH (g : V) (hg : c j g = kk j) : g ∈ H := by
    have hsq : ∑ y, (a (j, y + g) - a (j, y)) ^ 2 = 0 := by
      have e1 : ∑ y, a (j, y + g) * a (j, y + g) = kk j :=
        Fintype.sum_equiv (Equiv.addRight g) _ _ fun y => rfl
      have e2 : ∑ y, (a (j, y + g) - a (j, y)) ^ 2 =
          ∑ y, a (j, y + g) * a (j, y + g) - 2 * c j g + kk j := by
        simp only [hc_def, hkk_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e2, e1, hg]
      ring
    intro y
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg _)).1 hsq y
      (Finset.mem_univ _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hdk : (Nat.card H : ℤ) ∣ kk j :=
    card_dvd_sum_of_invariant H (fun y => a (j, y) * a (j, y)) fun y h hh => by
      have e : a (j, y + h) = a (j, y) := hh y
      change a (j, y + h) * a (j, y + h) = a (j, y) * a (j, y)
      rw [e]
  have hdc : (Nat.card H : ℤ) ∣ c j g₀ :=
    card_dvd_sum_of_invariant H (fun y => a (j, y + g₀) * a (j, y)) fun y h hh => by
      have e1 : a (j, y + g₀ + h) = a (j, y + g₀) := hh (y + g₀)
      have e2 : a (j, y + h) = a (j, y) := hh y
      change a (j, y + h + g₀) * a (j, y + h) = a (j, y + g₀) * a (j, y)
      rw [add_right_comm, e1, e2]
  have hHp : Nat.card H ∣ p := by
    have := dvd_sub hdk hdc
    rw [hjp, sub_sub_cancel] at this
    exact_mod_cast this
  have hHm : Nat.card H ∣ m := by
    rw [hm_def, ← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_addSubgroup_dvd_card H
  have hH1 : Nat.card H = 1 := by
    rcases (Nat.dvd_prime hp.out).1 hHp with h | h
    · exact h
    · exact absurd (h ▸ hHm) hpV
  have hbot : H = ⊥ := AddSubgroup.card_eq_one.1 hH1
  have hval (g : V) : c j g = kk j - p + if g = 0 then (p : ℤ) else 0 := by
    split_ifs with hg
    · rw [hg, hc0]; ring
    · have hne : c j g ≠ kk j := fun h => hg (by
        have := hmemH g h
        rwa [hbot, AddSubgroup.mem_bot] at this)
      rw [(hdich j g).resolve_left hne, add_zero]
  have hsumg : ∑ g, c j g = z j * z j := by
    simp only [hc_def, hz_def]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, mul_comm]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun g => rfl
  have hsumg' : ∑ g, c j g = m * (kk j - p) + p := by
    simp only [hval, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul, hm_def]
  have hz := mul_self_nonneg (z j)
  rw [← hsumg, hsumg'] at hz
  have hm3 : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hpm : (m : ℤ) + 2 ≤ p := by exact_mod_cast hlarge
  have h1 : 0 ≤ (m : ℤ) * (m - kk j) := mul_nonneg (by linarith) (by linarith [hkm j])
  have h2 : 0 ≤ ((m : ℤ) - 1) * (p - m - 2) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Rule P: no SDS when `p ∥ n`, `|G| = p m`, `p ∤ m`, `m ≥ 3` and `p ≥ m + 2`. -/
theorem not_hasSDS_of_large_prime {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ}
    (p m : ℕ) (hpp : p.Prime) (hcard : Fintype.card G = p * m) (hpm : ¬ p ∣ m)
    (hpn : (p : ℤ) ∣ k - lam) (hpn2 : ¬ (p : ℤ) ^ 2 ∣ k - lam) (hm : 3 ≤ m)
    (hlarge : m + 2 ≤ p) : ¬ HasSDS G k lam := by
  classical
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨⟨e⟩, hS⟩ := exists_addEquiv_zmod_prod (G := G) (p := p) (m := m)
    (by rw [Nat.card_eq_fintype_card, hcard]) hpm
  intro hG
  obtain ⟨D, hD⟩ := HasSDS.of_addEquiv e.symm hG
  have hV : Fintype.card (killedBy G m) = m := by rw [← Nat.card_eq_fintype_card, hS]
  exact false_of_large_prime hD hpn hpn2 (by rw [hV]; exact hpm) (by rw [hV]; exact hm)
    (by rw [hV]; exact hlarge)

end Rule

end Slice

end SignedDifferenceSets
