module

public import SignedDifferenceSets.Doubling

/-!
# The doubling (I21), forward direction, in general

P2's Remark `rem:doubling`: `u ∈ G` of order 2, `ρ : G → G/⟨u⟩`, `Z, T : G → {0, ±1}` with
the supports of `Z`, `uZ`, `T`, `uT` pairwise disjoint, `ρ(Z)` an SDS `(v/2, (k + λ)/4, λ/2)` and
`(1 − u) T T⁻¹ = (k − λ)/4 · (1 − u)`. Then `D = (1 + u) Z + (1 − u) T` is an SDS `(v, k, λ)`.
`isSDS_double` takes `ρ` as any surjection `φ` with kernel `{0, u}`; `isSDS_double_quot` is the
quotient itself; `isSDS_double_prod` is the split form on `ZMod 2 × K` (the converse of
`halves_of_isSDS`), and `hasSDS_prod_iff` joins the two.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace Doubling

/-- A sum over a finite group is invariant under a translation. -/
theorem sum_add_right {G : Type*} [AddCommGroup G] [Fintype G] (u : G) (F : G → ℤ) :
    ∑ x, F (x + u) = ∑ x, F x :=
  Fintype.sum_equiv (Equiv.addRight u) _ _ fun _ => rfl

/-- A sum over `G` of a function of `φ x`, for `φ` onto with kernel `{0, u}`, `u ≠ 0`, is twice
the sum over the image. -/
theorem sum_comp_two_to_one {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] (φ : G →+ H) (hφ : Function.Surjective φ) {u : G} (hu0 : u ≠ 0)
    (hker : ∀ g, φ g = 0 ↔ g = 0 ∨ g = u) (Q : H → ℤ) :
    ∑ x, Q (φ x) = 2 * ∑ h, Q h := by
  classical
  rw [Finset.sum_comp Q (⇑φ), Finset.image_univ_of_surjective hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  obtain ⟨a, rfl⟩ := hφ h
  have hfib : (Finset.univ.filter fun x => φ x = φ a) = {a, a + u} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      rcases (hker (x - a)).1 (by rw [map_sub, hx, sub_self]) with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (by rw [← h]; abel)
    · rintro (rfl | rfl)
      · rfl
      · rw [map_add, (hker u).2 (Or.inr rfl), add_zero]
  have hne : a ≠ a + u := fun h => hu0 (by simpa using h.symm)
  rw [hfib, Finset.card_pair hne, nsmul_eq_mul]
  norm_num

/-- The values of the doubled sign vector are signs, by the disjoint supports. -/
theorem sign_double_eq {a b c d : SignType} (h1 : a = 0 ∨ b = 0) (h2 : a = 0 ∨ c = 0)
    (h3 : a = 0 ∨ d = 0) (h4 : b = 0 ∨ c = 0) (h5 : b = 0 ∨ d = 0) (h6 : c = 0 ∨ d = 0) :
    ((SignType.sign ((a : ℤ) + b + c - d) : SignType) : ℤ) = (a : ℤ) + b + c - d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

end Doubling

open Doubling

/-- The doubling (P2, Remark `rem:doubling`): `u` of order 2, `φ : G → H` onto with kernel
`{0, u}` (the projection `ρ` to `G/⟨u⟩`), `Z, T : G → {0, ±1}` with the supports of `Z`, `uZ`,
`T`, `uT` pairwise disjoint, `Zbar = ρ(Z)` (`Zbar (φ g) = Z g + Z (g + u)`) an SDS `(k', λ')`
with `4k' = k + λ`, `2λ' = λ`, and `(1 − u) T T⁻¹ = k'' (1 − u)` with `4k'' = k − λ`. Then
`D = (1 + u) Z + (1 − u) T`, `D g = Z g + Z (g + u) + T g − T (g + u)`, is an SDS `(k, λ)`. -/
theorem isSDS_double {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H]
    [Fintype H] {k k' : ℕ} {lam lam' k'' : ℤ} (hk' : 4 * (k' : ℤ) = k + lam)
    (hl' : 2 * lam' = lam) (hk'' : 4 * k'' = k - lam) {u : G} (hu0 : u ≠ 0) (hu2 : u + u = 0)
    (φ : G →+ H) (hφ : Function.Surjective φ) (hker : ∀ g, φ g = 0 ↔ g = 0 ∨ g = u)
    {Z T : G → SignType}
    (hdisj : ∀ g, (Z g = 0 ∨ Z (g + u) = 0) ∧ (Z g = 0 ∨ T g = 0) ∧
      (Z g = 0 ∨ T (g + u) = 0) ∧ (Z (g + u) = 0 ∨ T g = 0) ∧
      (Z (g + u) = 0 ∨ T (g + u) = 0) ∧ (T g = 0 ∨ T (g + u) = 0))
    {Zbar : H → SignType} (hZbar : ∀ g, (Zbar (φ g) : ℤ) = Z g + Z (g + u))
    (hZ : IsSDS k' lam' Zbar)
    (hT : ∀ g, ∑ x, (T x : ℤ) * T (x + g) - ∑ x, (T x : ℤ) * T (x + (g + u)) =
      k'' * ((if g = 0 then 1 else 0) - (if g = u then 1 else 0))) :
    ∃ D : G → SignType, IsSDS k lam D ∧
      ∀ g, (D g : ℤ) = Z g + Z (g + u) + T g - T (g + u) := by
  set z : G → ℤ := fun x => Z x
  set t : G → ℤ := fun x => T x
  -- `A = (1 + u) Z` is `u`-invariant, `B = (1 − u) T` is `u`-odd
  set A : G → ℤ := fun x => z x + z (x + u)
  set B : G → ℤ := fun x => t x - t (x + u)
  have hxuu : ∀ x : G, x + u + u = x := fun x => by rw [add_assoc, hu2, add_zero]
  have hA : ∀ x, A (x + u) = A x := fun x => by simp only [A, hxuu]; ring
  have hB : ∀ x, B (x + u) = -B x := fun x => by simp only [B, hxuu]; ring
  set Dv : G → ℤ := fun x => A x + B x
  -- the cross terms vanish: reindexing by `x ↦ x + u` negates them
  have hAB : ∀ g, ∑ x, A x * B (x + g) = 0 := fun g => by
    have h := sum_add_right u fun x => A x * B (x + g)
    simp only [add_right_comm _ u g, hA, hB, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  have hBA : ∀ g, ∑ x, B x * A (x + g) = 0 := fun g => by
    have h := sum_add_right u fun x => B x * A (x + g)
    simp only [add_right_comm _ u g, hA, hB, neg_mul, Finset.sum_neg_distrib] at h
    linarith
  have hAA : ∀ g, ∑ x, A x * A (x + g) = 2 * ∑ x, z x * A (x + g) := fun g => by
    have h := sum_add_right u fun x => z x * A (x + g)
    simp only [add_right_comm _ u g, hA] at h
    have e : ∑ x, A x * A (x + g) = ∑ x, z x * A (x + g) + ∑ x, z (x + u) * A (x + g) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [A]; ring
    linarith
  have hBB : ∀ g, ∑ x, B x * B (x + g) = 2 * ∑ x, t x * B (x + g) := fun g => by
    have h := sum_add_right u fun x => t x * B (x + g)
    simp only [add_right_comm _ u g, hB, mul_neg, Finset.sum_neg_distrib] at h
    have e : ∑ x, B x * B (x + g) = ∑ x, t x * B (x + g) - ∑ x, t (x + u) * B (x + g) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [B]; ring
    linarith
  have hcorr : ∀ g, ∑ x, Dv x * Dv (x + g) =
      2 * ∑ x, z x * A (x + g) + 2 * ∑ x, t x * B (x + g) := fun g => by
    have e : ∀ x, Dv x * Dv (x + g) =
        A x * A (x + g) + A x * B (x + g) + B x * A (x + g) + B x * B (x + g) := fun x => by
      simp only [Dv]; ring
    simp only [e, Finset.sum_add_distrib, hAB, hBA, hAA, hBB]
    ring
  -- the `Z`-part is `ρ(Z)`'s autocorrelation at `φ g`
  have hZpart : ∀ g, ∑ x, z x * A (x + g) = ∑ h, (Zbar h : ℤ) * Zbar (h + φ g) := fun g => by
    have hAφ : ∀ x, A x = Zbar (φ x) := fun x => (hZbar x).symm
    have h1 := sum_add_right u fun x => z x * A (x + g)
    simp only [add_right_comm _ u g, hA] at h1
    have h2 : ∑ x, (Zbar (φ x) : ℤ) * Zbar (φ x + φ g) =
        2 * ∑ h, (Zbar h : ℤ) * Zbar (h + φ g) :=
      sum_comp_two_to_one φ hφ hu0 hker fun h => (Zbar h : ℤ) * Zbar (h + φ g)
    have h3 : ∑ x, (Zbar (φ x) : ℤ) * Zbar (φ x + φ g) =
        ∑ x, z x * A (x + g) + ∑ x, z (x + u) * A (x + g) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← map_add φ x g, ← hAφ, ← hAφ]
      simp only [A]; ring
    linarith
  have hZ0 : ∑ y, (Zbar y : ℤ) * Zbar (y + 0) = k' := by
    simp only [add_zero]
    rw [← hZ.1]
    exact (card_ne_zero_eq_sum_sq Zbar).symm
  have hTpart : ∀ g, ∑ x, t x * B (x + g) =
      k'' * ((if g = 0 then 1 else 0) - (if g = u then 1 else 0)) := fun g => by
    rw [← hT g, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [B, t, add_assoc]; ring
  have hDcorr : ∀ g, ∑ x, Dv x * Dv (x + g) = if g = 0 then (k : ℤ) else lam := by
    intro g
    rw [hcorr, hZpart, hTpart]
    by_cases h0 : g = 0
    · rw [(hker g).2 (Or.inl h0), hZ0, ite_eq_left h0, ite_eq_left h0,
        ite_eq_right fun h => hu0 (h.symm.trans h0)]
      linarith
    by_cases hu : g = u
    · rw [(hker g).2 (Or.inr hu), hZ0, ite_eq_right h0, ite_eq_right h0, ite_eq_left hu]
      linarith
    · rw [hZ.2 _ fun h => ((hker g).1 h).elim h0 hu, ite_eq_right h0, ite_eq_right h0,
        ite_eq_right hu]
      linarith
  -- the sign vector
  have hval : ∀ g, ((SignType.sign (Dv g) : SignType) : ℤ) = Dv g ∧
      Dv g = (Z g : ℤ) + Z (g + u) + T g - T (g + u) := fun g => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdisj g
    have e : Dv g = (Z g : ℤ) + Z (g + u) + T g - T (g + u) := by
      simp only [Dv, A, B, z, t]; ring
    rw [e]
    exact ⟨sign_double_eq h1 h2 h3 h4 h5 h6, rfl⟩
  refine ⟨fun g => SignType.sign (Dv g), ⟨?_, fun g hg => ?_⟩, fun g => ?_⟩
  · have h := card_ne_zero_eq_sum_sq fun g => SignType.sign (Dv g)
    simp only [fun g => (hval g).1] at h
    have h0 := hDcorr 0
    rw [ite_eq_left rfl] at h0
    simp only [add_zero] at h0
    exact_mod_cast h.trans h0
  · simp only [fun g => (hval g).1]
    rw [hDcorr g, ite_eq_right hg]
  · exact ((hval g).1).trans (hval g).2

/-- The doubling with `ρ` the projection to the quotient `G ⧸ ⟨u⟩`. -/
theorem isSDS_double_quot {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k k' : ℕ} {lam lam' k'' : ℤ} (hk' : 4 * (k' : ℤ) = k + lam)
    (hl' : 2 * lam' = lam) (hk'' : 4 * k'' = k - lam) {u : G} (hu0 : u ≠ 0) (hu2 : u + u = 0)
    [Fintype (G ⧸ AddSubgroup.zmultiples u)] {Z T : G → SignType}
    (hdisj : ∀ g, (Z g = 0 ∨ Z (g + u) = 0) ∧ (Z g = 0 ∨ T g = 0) ∧
      (Z g = 0 ∨ T (g + u) = 0) ∧ (Z (g + u) = 0 ∨ T g = 0) ∧
      (Z (g + u) = 0 ∨ T (g + u) = 0) ∧ (T g = 0 ∨ T (g + u) = 0))
    {Zbar : G ⧸ AddSubgroup.zmultiples u → SignType}
    (hZbar : ∀ g : G, (Zbar g : ℤ) = Z g + Z (g + u)) (hZ : IsSDS k' lam' Zbar)
    (hT : ∀ g, ∑ x, (T x : ℤ) * T (x + g) - ∑ x, (T x : ℤ) * T (x + (g + u)) =
      k'' * ((if g = 0 then 1 else 0) - (if g = u then 1 else 0))) :
    ∃ D : G → SignType, IsSDS k lam D ∧
      ∀ g, (D g : ℤ) = Z g + Z (g + u) + T g - T (g + u) := by
  have hord : addOrderOf u = 2 := addOrderOf_eq_prime (by rw [two_nsmul, hu2]) hu0
  have hker : ∀ g, QuotientAddGroup.mk' (AddSubgroup.zmultiples u) g = 0 ↔ g = 0 ∨ g = u := by
    intro g
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rw [← mod_addOrderOf_zsmul, hord]
      rcases Int.emod_two_eq_zero_or_one n with h | h <;> rw [Nat.cast_ofNat, h] <;> simp
    · rintro (h | h)
      · exact ⟨0, by rw [h, zero_zsmul]⟩
      · exact ⟨1, by rw [h, one_zsmul]⟩
  exact isSDS_double hk' hl' hk'' hu0 hu2 (QuotientAddGroup.mk' _)
    (QuotientAddGroup.mk'_surjective _) hker hdisj hZbar hZ hT

/-- The split form (P2, last sentence of Remark `rem:doubling`, the converse of
`halves_of_isSDS`): disjointly supported SDSs `Z` `(k', λ')` and `T` `(k'', 0)` on `K`, with
`4k' = k + λ`, `2λ' = λ`, `4k'' = k − λ`, give an SDS `(k, λ)` on `ZMod 2 × K` with
`D(0, y) = Z y + T y` and `D(1, y) = Z y − T y`. -/
theorem isSDS_double_prod {K : Type} [AddCommGroup K] [Fintype K]
    {k k' k'' : ℕ} {lam lam' : ℤ}
    (hk' : 4 * (k' : ℤ) = k + lam) (hl' : 2 * lam' = lam) (hk'' : 4 * (k'' : ℤ) = k - lam)
    {Z T : K → SignType} (hZ : IsSDS k' lam' Z) (hT : IsSDS k'' 0 T)
    (hdisj : ∀ y, Z y = 0 ∨ T y = 0) :
    ∃ D : ZMod 2 × K → SignType, IsSDS k lam D ∧
      ∀ y, (D (0, y) : ℤ) = Z y + T y ∧ (D (1, y) : ℤ) = Z y - T y := by
  classical
  set Z' : ZMod 2 × K → SignType := fun x => if x.1 = 0 then Z x.2 else 0
  set T' : ZMod 2 × K → SignType := fun x => if x.1 = 0 then T x.2 else 0
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hu0 : ((1 : ZMod 2), (0 : K)) ≠ 0 := fun h => h10 (congrArg Prod.fst h)
  have hu2 : ((1 : ZMod 2), (0 : K)) + (1, 0) = 0 := Prod.ext h11 (add_zero (0 : K))
  have hker : ∀ g : ZMod 2 × K, AddMonoidHom.snd (ZMod 2) K g = 0 ↔ g = 0 ∨ g = (1, 0) := by
    rintro ⟨a, y⟩
    rcases h2 a with rfl | rfl <;> simp [Prod.ext_iff, h10, h01]
  have hdisj' : ∀ g : ZMod 2 × K, (Z' g = 0 ∨ Z' (g + (1, 0)) = 0) ∧ (Z' g = 0 ∨ T' g = 0) ∧
      (Z' g = 0 ∨ T' (g + (1, 0)) = 0) ∧ (Z' (g + (1, 0)) = 0 ∨ T' g = 0) ∧
      (Z' (g + (1, 0)) = 0 ∨ T' (g + (1, 0)) = 0) ∧ (T' g = 0 ∨ T' (g + (1, 0)) = 0) := by
    rintro ⟨a, y⟩
    rcases h2 a with rfl | rfl <;> simp [Z', T', h11, h10, hdisj y]
  have hZbar : ∀ g : ZMod 2 × K,
      (Z (AddMonoidHom.snd (ZMod 2) K g) : ℤ) = Z' g + Z' (g + (1, 0)) := by
    rintro ⟨a, y⟩
    rcases h2 a with rfl | rfl <;> simp [Z', h11, h10]
  have hTc : ∀ h : K, ∑ y, (T y : ℤ) * T (y + h) = if h = 0 then (k'' : ℤ) else 0 := by
    intro h
    split_ifs with h0
    · subst h0
      simp only [add_zero]
      rw [← hT.1]
      exact (card_ne_zero_eq_sum_sq T).symm
    · exact hT.2 h h0
  have hT'c : ∀ g : ZMod 2 × K, ∑ x, (T' x : ℤ) * T' (x + g) =
      if g.1 = 0 then (if g.2 = 0 then (k'' : ℤ) else 0) else 0 := by
    rintro ⟨a, h⟩
    rw [sum_zmod_two_prod]
    rcases h2 a with rfl | rfl
    · simp [T', hTc, h10]
    · simp [T', h11, h10]
  have hT' : ∀ g : ZMod 2 × K, ∑ x, (T' x : ℤ) * T' (x + g) -
      ∑ x, (T' x : ℤ) * T' (x + (g + (1, 0))) =
      (k'' : ℤ) * ((if g = 0 then 1 else 0) - (if g = (1, 0) then 1 else 0)) := by
    rintro ⟨a, h⟩
    rw [hT'c, hT'c]
    rcases h2 a with rfl | rfl <;> by_cases h0 : h = 0 <;> simp [h0, h11, h10, h01, Prod.ext_iff]
  obtain ⟨D, hD, hDv⟩ := isSDS_double (k'' := (k'' : ℤ)) hk' hl' hk'' hu0 hu2
    (AddMonoidHom.snd (ZMod 2) K) (fun y => ⟨(0, y), rfl⟩) hker hdisj' hZbar hZ hT'
  refine ⟨D, hD, fun y => ⟨?_, ?_⟩⟩
  · rw [hDv]
    simp [Z', T', h10]
  · rw [hDv]
    simp [Z', T', h11, h10]

/-- C26/C37's halving and the doubling together: with `2` self-conjugate on `K`
(`2 ^ i • x = −x`), `4k' = k + λ`, `2λ' = λ`, `4k'' = k − λ`, `ZMod 2 × K` has an SDS `(k, λ)`
exactly when `K` has disjointly supported SDSs `(k', λ')` and `(k'', 0)`. -/
theorem hasSDS_prod_iff {K : Type} [AddCommGroup K] [Fintype K] {i k k' k'' : ℕ}
    {lam lam' : ℤ} (hi : 0 < i) (hc : ∀ x : K, 2 ^ i • x = -x) (hk' : 4 * (k' : ℤ) = k + lam)
    (hl' : 2 * lam' = lam) (hk'' : 4 * (k'' : ℤ) = k - lam) :
    HasSDS (ZMod 2 × K) k lam ↔
      ∃ Z T : K → SignType, IsSDS k' lam' Z ∧ IsSDS k'' 0 T ∧ ∀ y, Z y = 0 ∨ T y = 0 := by
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨Z, T, hZ, hT, hdisj, -⟩ :=
      halves_of_isSDS hi hc ⟨(k'' : ℤ), by rw [← hk'']; norm_num⟩ hk' hl' hk'' hD
    exact ⟨Z, T, hZ, hT, hdisj⟩
  · rintro ⟨Z, T, hZ, hT, hdisj⟩
    obtain ⟨D, hD, -⟩ := isSDS_double_prod hk' hl' hk'' hZ hT hdisj
    exact ⟨D, hD⟩

end SignedDifferenceSets
