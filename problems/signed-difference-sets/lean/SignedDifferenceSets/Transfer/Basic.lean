module

public import SignedDifferenceSets.Statement

/-!
# Transfer of signed difference sets between groups of the same order

`N ≤ G`, `D : G → SignType`. `D` is *cross-constant* over `N` (`CrossConst`) when for any two
distinct cosets `x + N ≠ y + N` the cross-correlation `m ↦ ∑_{a ∈ N} D(x + a) D(y + a + m)` is
constant on `N` (in character terms: every nontrivial character of `N` is nonzero on at most one
coset piece of `D`, the building-set property of Davis–Jedwab). Then off `N` the autocorrelation
of `D` is read off its coset sums `σ(x) = ∑_{a ∈ N} D(x + a)` alone:
`|N|² ∑ D(x) D(τ x) = ∑ σ(x) σ(τ x)` for any `τ` that commutes with `N` and leaves cosets
(`card_sq_mul_sum`).

So `D` can be carried to another group `H` along any bijection `β : G ≃ H` with
`β (x + m) = β x + φ m` (`m ∈ N`, `φ` injective on `N`): `D ∘ β⁻¹` is an SDS as soon as the carried
coset sums have autocorrelation `λ |N|²` off `φ N` (`isSDS_comp_symm`). Two cases need nothing more:
* `hasSDS_of_quotientEquiv`: `N ≃+ N'`, `G ⧸ N ≃+ H ⧸ N'` (any extension of the same two groups);
* `hasSDS_of_flat`: `N ≃+ N'`, `|G| = |H|`, and `σ` takes one value on every coset but one.
-/

@[expose] public section

namespace SignedDifferenceSets
namespace Transfer

open Finset

section Basic

variable {G : Type*} [AddCommGroup G] [Fintype G] (N : AddSubgroup G) [DecidablePred (· ∈ N)]

/-- The coset sum `σ(x) = ∑_{a ∈ N} D(x + a)`. -/
def cosetSum (D : G → SignType) (x : G) : ℤ := ∑ a : N, (D (x + a) : ℤ)

/-- Cross-constant over `N`: between two distinct cosets the cross-correlation of `D` does not
depend on the shift inside `N`. -/
def CrossConst (D : G → SignType) : Prop :=
  ∀ x y : G, y - x ∉ N → ∀ m ∈ N,
    ∑ a : N, (D (x + a) : ℤ) * D (y + a + m) = ∑ a : N, (D (x + a) : ℤ) * D (y + a)

variable {N}

theorem cosetSum_add (D : G → SignType) (y : G) {a : G} (ha : a ∈ N) :
    cosetSum N D (y + a) = cosetSum N D y := by
  unfold cosetSum
  exact Fintype.sum_equiv (Equiv.addLeft (⟨a, ha⟩ : N)) _ _ (fun b => by simp [add_assoc])

theorem cosetSum_eq_of_sub_mem (D : G → SignType) {y z : G} (h : z - y ∈ N) :
    cosetSum N D z = cosetSum N D y := by
  have := cosetSum_add D y h
  rwa [show y + (z - y) = z by abel] at this

/-- Averaging over `N`: `∑ₓ ∑_{a ∈ N} f(x + a) = |N| ∑ₓ f(x)`. -/
theorem sum_sum_add (f : G → ℤ) :
    ∑ x, ∑ a : N, f (x + a) = (Fintype.card N : ℤ) * ∑ x, f x := by
  rw [Finset.sum_comm]
  have : ∀ a : N, ∑ x, f (x + a) = ∑ x, f x := fun a =>
    Fintype.sum_equiv (Equiv.addRight (a : G)) _ _ (fun _ => rfl)
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The coset reduction: for `τ` commuting with `N` and leaving every coset,
`|N|² ∑ₓ D(x) D(τ x) = ∑ₓ σ(x) σ(τ x)`. -/
theorem card_sq_mul_sum {D : G → SignType} (hC : CrossConst N D) (τ : G → G)
    (hτ : ∀ x, ∀ a ∈ N, τ (x + a) = τ x + a) (hout : ∀ x, τ x - x ∉ N) :
    (Fintype.card N : ℤ) ^ 2 * ∑ x, (D x : ℤ) * D (τ x) =
      ∑ x, cosetSum N D x * cosetSum N D (τ x) := by
  have h1 : (Fintype.card N : ℤ) * ∑ x, (D x : ℤ) * D (τ x) =
      ∑ x, ∑ a : N, (D (x + a) : ℤ) * D (τ x + a) := by
    rw [← sum_sum_add (N := N) (fun x => (D x : ℤ) * D (τ x))]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hτ x a a.2]
  have h2 : ∀ x, (Fintype.card N : ℤ) * ∑ a : N, (D (x + a) : ℤ) * D (τ x + a) =
      cosetSum N D x * cosetSum N D (τ x) := by
    intro x
    have hc := hC x (τ x) (hout x)
    calc (Fintype.card N : ℤ) * ∑ a : N, (D (x + a) : ℤ) * D (τ x + a)
        = ∑ _m : N, ∑ a : N, (D (x + a) : ℤ) * D (τ x + a) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ m : N, ∑ a : N, (D (x + a) : ℤ) * D (τ x + a + m) :=
          Finset.sum_congr rfl fun m _ => (hc m m.2).symm
      _ = ∑ a : N, (D (x + a) : ℤ) * cosetSum N D (τ x + a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [cosetSum, Finset.mul_sum]
      _ = cosetSum N D x * cosetSum N D (τ x) := by
          rw [cosetSum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [cosetSum_add D (τ x) a.2]
  calc (Fintype.card N : ℤ) ^ 2 * ∑ x, (D x : ℤ) * D (τ x)
      = (Fintype.card N : ℤ) * ((Fintype.card N : ℤ) * ∑ x, (D x : ℤ) * D (τ x)) := by ring
    _ = ∑ x, cosetSum N D x * cosetSum N D (τ x) := by
      rw [h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => h2 x

end Basic

section Transfer

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {N : AddSubgroup G} [DecidablePred (· ∈ N)]

/-- The transfer theorem. `D` is cross-constant over `N`, has `k` marked points and signed count
`λ` at every nonzero shift in `N`; `β : G ≃ H` satisfies `β (x + m) = β x + φ m` on `N`; and the
carried coset sums `σ ∘ β⁻¹` have autocorrelation `λ |N|²` at every `h ∉ φ N`.
Then `D ∘ β⁻¹` is an SDS (|H|, k, λ) in `H`. -/
theorem isSDS_comp_symm {k : ℕ} {lam : ℤ} {D : G → SignType}
    (hk : (univ.filter fun x => D x ≠ 0).card = k)
    (hN : ∀ m ∈ N, m ≠ 0 → ∑ x, (D x : ℤ) * D (x + m) = lam)
    (hC : CrossConst N D) (β : G ≃ H) (φ : G → H)
    (hβ : ∀ x, ∀ m ∈ N, β (x + m) = β x + φ m)
    (hW : ∀ h : H, (∀ m ∈ N, φ m ≠ h) →
      ∑ u, cosetSum N D (β.symm u) * cosetSum N D (β.symm (u + h)) =
        lam * (Fintype.card N : ℤ) ^ 2) :
    IsSDS k lam (D ∘ β.symm) := by
  refine ⟨?_, fun h hh => ?_⟩
  · rw [← hk]
    exact Finset.card_bij (fun u _ => β.symm u) (by simp) (by simp)
      (fun x hx => ⟨β x, by simpa using hx, by simp⟩)
  · have hsum : ∑ u, ((D ∘ β.symm) u : ℤ) * ((D ∘ β.symm) (u + h) : ℤ) =
        ∑ x, (D x : ℤ) * D (β.symm (β x + h)) :=
      Fintype.sum_equiv β.symm _ _ (fun u => by simp)
    rw [hsum]
    have hφ0 : φ 0 = 0 := by
      have := hβ 0 0 N.zero_mem
      simpa using this
    by_cases hin : ∃ m ∈ N, φ m = h
    · obtain ⟨m, hm, rfl⟩ := hin
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hh hφ0
      rw [← hN m hm hm0]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hβ x m hm, Equiv.symm_apply_apply]
    · push Not at hin
      let τ : G → G := fun x => β.symm (β x + h)
      have hτ : ∀ x, ∀ a ∈ N, τ (x + a) = τ x + a := by
        intro x a ha
        apply β.injective
        simp only [τ, Equiv.apply_symm_apply, hβ _ a ha]
        abel
      have hout : ∀ x, τ x - x ∉ N := by
        intro x hmem
        apply hin (τ x - x) hmem
        have h1 := hβ x (τ x - x) hmem
        rw [show x + (τ x - x) = τ x by abel] at h1
        simp only [τ, Equiv.apply_symm_apply] at h1
        exact (add_left_cancel h1).symm
      have key := card_sq_mul_sum hC τ hτ hout
      have hre : ∑ x, cosetSum N D x * cosetSum N D (τ x) =
          ∑ u, cosetSum N D (β.symm u) * cosetSum N D (β.symm (u + h)) :=
        (Fintype.sum_equiv β.symm _ _ (fun u => by simp [τ])).symm
      have hpos : (0 : ℤ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
      have := key.trans (hre.trans (hW h hin))
      exact mul_left_cancel₀ (pow_ne_zero 2 hpos.ne') (this.trans (mul_comm _ _))

/-- The extension of `φ : N ≃+ N'` by `0` off `N`. -/
noncomputable def extendHom {N' : AddSubgroup H} (φ : N ≃+ N') (m : G) : H :=
  if hm : m ∈ N then (φ ⟨m, hm⟩ : H) else 0

/-- The bijection of `G` and `H` through coset representatives: `x = (x + N).out + r` goes to
`(e (x + N)).out + φ r`. -/
noncomputable def coseted {N' : AddSubgroup H} (e : G ⧸ N ≃ H ⧸ N') (φ : N ≃+ N') (x : G) : H :=
  (e (x : G ⧸ N)).out + extendHom φ (x - (x : G ⧸ N).out)

omit [Fintype G] [Fintype H] [DecidablePred (· ∈ N)] in
theorem out_sub_mem (x : G) : x - (x : G ⧸ N).out ∈ N := by
  have := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (x : G ⧸ N))
  rwa [neg_add_eq_sub] at this

omit [Fintype G] [Fintype H] in
theorem extendHom_mem {N' : AddSubgroup H} (φ : N ≃+ N') {m : G} (hm : m ∈ N) :
    extendHom φ m = (φ ⟨m, hm⟩ : H) := by
  simp [extendHom, hm]

omit [Fintype G] [Fintype H] in
theorem extendHom_mem_N' {N' : AddSubgroup H} (φ : N ≃+ N') (m : G) : extendHom φ m ∈ N' := by
  unfold extendHom
  split_ifs
  · exact (φ _).2
  · exact N'.zero_mem

omit [Fintype G] [Fintype H] in
theorem mk_coseted {N' : AddSubgroup H} (e : G ⧸ N ≃ H ⧸ N') (φ : N ≃+ N') (x : G) :
    ((coseted e φ x : H) : H ⧸ N') = e (x : G ⧸ N) := by
  unfold coseted
  rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
    (QuotientAddGroup.eq_zero_iff _).mpr (extendHom_mem_N' φ _), add_zero]

omit [Fintype G] [Fintype H] in
theorem coseted_add {N' : AddSubgroup H} (e : G ⧸ N ≃ H ⧸ N') (φ : N ≃+ N') (x : G) {m : G}
    (hm : m ∈ N) : coseted e φ (x + m) = coseted e φ x + extendHom φ m := by
  have hq : ((x + m : G) : G ⧸ N) = (x : G ⧸ N) := by
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff m).mpr hm, add_zero]
  unfold coseted
  rw [hq, add_assoc]
  congr 1
  have h1 := out_sub_mem (N := N) x
  rw [extendHom_mem φ (show x + m - (x : G ⧸ N).out ∈ N by
      rw [show x + m - (x : G ⧸ N).out = (x - (x : G ⧸ N).out) + m by abel]
      exact N.add_mem h1 hm),
    extendHom_mem φ h1, extendHom_mem φ hm, ← AddSubgroup.coe_add, ← map_add]
  congr 2
  ext
  simp only [AddSubgroup.coe_add]
  abel

omit [Fintype G] [Fintype H] in
theorem coseted_injective {N' : AddSubgroup H} (e : G ⧸ N ≃ H ⧸ N') (φ : N ≃+ N') :
    Function.Injective (coseted e φ) := by
  intro x y hxy
  have hq : (x : G ⧸ N) = (y : G ⧸ N) := by
    have := congrArg (fun z : H => (z : H ⧸ N')) hxy
    simp only [mk_coseted] at this
    exact e.injective this
  unfold coseted at hxy
  rw [hq] at hxy
  have h2 := add_left_cancel hxy
  have hx := out_sub_mem (N := N) x
  have hy := out_sub_mem (N := N) y
  rw [hq] at hx
  rw [extendHom_mem φ hx, extendHom_mem φ hy] at h2
  have h3 := φ.injective (Subtype.ext h2)
  have h4 := congrArg Subtype.val h3
  simp only at h4
  exact sub_left_injective h4

omit [DecidablePred (· ∈ N)] in
theorem card_eq_of_equivs {N' : AddSubgroup H} (e : G ⧸ N ≃ H ⧸ N') (φ : N ≃+ N') :
    Fintype.card G = Fintype.card H := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N,
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N',
    Nat.card_congr e, Nat.card_congr φ.toEquiv]

/-- `coseted` as an equivalence. -/
noncomputable def cosetedEquiv {N' : AddSubgroup H} (e : G ⧸ N ≃ H ⧸ N') (φ : N ≃+ N') : G ≃ H :=
  Equiv.ofBijective (coseted e φ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨coseted_injective e φ, card_eq_of_equivs e φ⟩)

omit [Fintype G] [Fintype H] in
theorem not_mem_of_forall_ne {N' : AddSubgroup H} (φ : N ≃+ N') {h : H}
    (hin : ∀ m ∈ N, extendHom φ m ≠ h) : h ∉ N' := by
  intro hh
  apply hin _ (φ.symm ⟨h, hh⟩).2
  rw [extendHom_mem φ (φ.symm ⟨h, hh⟩).2]
  simp

/-- An SDS that is cross-constant over `N` gives one in every `H` with `N' ≃+ N` and
`H ⧸ N' ≃+ G ⧸ N`: the SDS sees only the two groups, never the extension. -/
theorem hasSDS_of_quotientEquiv {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (hC : CrossConst N D) (N' : AddSubgroup H) (e : G ⧸ N ≃+ H ⧸ N') (φ : N ≃+ N') :
    HasSDS H k lam := by
  classical
  let β := cosetedEquiv e.toEquiv φ
  have hβ : ∀ x, ∀ m ∈ N, β (x + m) = β x + extendHom φ m := fun x m hm =>
    coseted_add e.toEquiv φ x hm
  have hmk : ∀ x, ((β x : H) : H ⧸ N') = e (x : G ⧸ N) := mk_coseted e.toEquiv φ
  refine ⟨D ∘ β.symm, isSDS_comp_symm hD.1 (fun m _ hm0 => hD.2 m hm0) hC β (extendHom φ) hβ
    (fun h hin => ?_)⟩
  have hN' := not_mem_of_forall_ne φ hin
  set g := β.symm h with hg
  have hgN : g ∉ N := by
    intro hgm
    apply hN'
    have := hmk g
    rw [hg, Equiv.apply_symm_apply, (QuotientAddGroup.eq_zero_iff g).mpr hgm, map_zero] at this
    exact (QuotientAddGroup.eq_zero_iff h).mp this
  have hsame : ∀ x, cosetSum N D (β.symm (β x + h)) = cosetSum N D (x + g) := by
    intro x
    apply cosetSum_eq_of_sub_mem
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    apply e.injective
    rw [← hmk (β.symm (β x + h)), Equiv.apply_symm_apply, QuotientAddGroup.mk_add, hmk,
      QuotientAddGroup.mk_add, map_add, ← hmk g, hg, Equiv.apply_symm_apply]
  have hτ : ∀ x, ∀ a ∈ N, x + a + g = x + g + a := fun _ _ _ => by abel
  have hout : ∀ x, x + g - x ∉ N := fun x => by rwa [show x + g - x = g by abel]
  have key := card_sq_mul_sum hC (fun x => x + g) hτ hout
  calc ∑ u, cosetSum N D (β.symm u) * cosetSum N D (β.symm (u + h))
      = ∑ x, cosetSum N D x * cosetSum N D (β.symm (β x + h)) :=
        Fintype.sum_equiv β.symm _ _ (fun u => by simp)
    _ = ∑ x, cosetSum N D x * cosetSum N D (x + g) :=
        Finset.sum_congr rfl fun x _ => by rw [hsame]
    _ = (Fintype.card N : ℤ) ^ 2 * ∑ x, (D x : ℤ) * D (x + g) := key.symm
    _ = lam * (Fintype.card N : ℤ) ^ 2 := by rw [hD.2 g (fun h0 => hgN (h0 ▸ N.zero_mem))]; ring

end Transfer

section Flat

/-- A function on `K` equal to `b` off the coset `c + M` and to `b + d` on it has autocorrelation
`b² |K| + 2 b d |M|` at every `h ∉ M`. -/
theorem sum_flat {K : Type*} [AddCommGroup K] [Fintype K] (M : AddSubgroup K)
    [DecidablePred (· ∈ M)] (f : K → ℤ) (b d : ℤ) (c : K)
    (hf : ∀ u, f u = b + if u - c ∈ M then d else 0) {h : K} (hh : h ∉ M) :
    ∑ u, f u * f (u + h) = b ^ 2 * Fintype.card K + 2 * b * d * Fintype.card M := by
  have hI : ∀ t : K, ∑ u, (if u + t - c ∈ M then d else 0) = d * Fintype.card M := by
    intro t
    rw [Fintype.sum_equiv (Equiv.addRight (t - c)) (fun u => if u + t - c ∈ M then d else 0)
      (fun u => if u ∈ M then d else 0) (fun u => by
        change (if u + t - c ∈ M then d else 0) = if u + (t - c) ∈ M then d else 0
        rw [add_sub_assoc])]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_comm, Fintype.card_subtype]
  have hII : ∑ u, (if u - c ∈ M then d else 0) * (if u + h - c ∈ M then d else 0) = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : u - c ∈ M
    · have h2 : u + h - c ∉ M := by
        intro h2
        apply hh
        have := M.sub_mem h2 h1
        rwa [show u + h - c - (u - c) = h by abel] at this
      simp [h2]
    · simp [h1]
  have h0 := hI 0
  simp only [add_zero] at h0
  have hh' := hI h
  simp_rw [hf]
  have : ∀ u : K, (b + if u - c ∈ M then d else 0) * (b + if u + h - c ∈ M then d else 0) =
      b ^ 2 + b * (if u + h - c ∈ M then d else 0) + b * (if u - c ∈ M then d else 0) +
        (if u - c ∈ M then d else 0) * (if u + h - c ∈ M then d else 0) := fun u => by ring
  simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hII, h0, hh']
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  {N : AddSubgroup G} [DecidablePred (· ∈ N)]

/-- The flat transfer: an SDS cross-constant over `N` whose coset sums take one value `b` on
every coset but `x₀ + N` gives one in every `H` of the same order with a subgroup `N' ≃+ N`. -/
theorem hasSDS_of_flat {k : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (hC : CrossConst N D) (N' : AddSubgroup H) (φ : N ≃+ N')
    (hcard : Fintype.card G = Fintype.card H) (x₀ : G) (b : ℤ)
    (hflat : ∀ x, x - x₀ ∉ N → cosetSum N D x = b) : HasSDS H k lam := by
  classical
  have hNN : Fintype.card N = Fintype.card N' := Fintype.card_congr φ.toEquiv
  have hq : Nat.card (G ⧸ N) = Nat.card (H ⧸ N') := by
    have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N
    have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N'
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := N)] at h1
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := N')] at h2
    have hpos : 0 < Fintype.card N := Fintype.card_pos
    rw [hcard, h2, ← hNN] at h1
    exact (Nat.eq_of_mul_eq_mul_right hpos h1).symm
  let e : G ⧸ N ≃ H ⧸ N' := (Finite.card_eq.mp hq).some
  let β := cosetedEquiv e φ
  have hβ : ∀ x, ∀ m ∈ N, β (x + m) = β x + extendHom φ m := fun x m hm =>
    coseted_add e φ x hm
  have hmk : ∀ x, ((β x : H) : H ⧸ N') = e (x : G ⧸ N) := mk_coseted e φ
  set d := cosetSum N D x₀ - b with hd
  have hσ : ∀ x, cosetSum N D x = b + if x - x₀ ∈ N then d else 0 := by
    intro x
    by_cases hx : x - x₀ ∈ N
    · simp only [hx, ↓reduceIte]
      rw [cosetSum_eq_of_sub_mem D hx, hd]
      ring
    · simp only [hx, ↓reduceIte, add_zero]
      exact hflat x hx
  have hσ' : ∀ u, cosetSum N D (β.symm u) = b + if u - β x₀ ∈ N' then d else 0 := by
    intro u
    rw [hσ]
    congr 2
    apply propext
    rw [← QuotientAddGroup.eq_iff_sub_mem, ← QuotientAddGroup.eq_iff_sub_mem]
    constructor
    · intro h1
      rw [show u = β (β.symm u) by simp, hmk, hmk, h1]
    · intro h1
      apply e.injective
      rw [← hmk, ← hmk, Equiv.apply_symm_apply, h1]
  refine ⟨D ∘ β.symm, isSDS_comp_symm hD.1 (fun m _ hm0 => hD.2 m hm0) hC β (extendHom φ) hβ
    (fun h hin => ?_)⟩
  have hN' := not_mem_of_forall_ne φ hin
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ N := by
    by_contra hall
    push Not at hall
    have h1 : Fintype.card N = Fintype.card G :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv hall)
    have h2 : Fintype.card N' < Fintype.card H := by
      have := Fintype.card_subtype_lt (p := fun y : H => y ∈ N') hN'
      convert this using 1
    omega
  have hτ : ∀ x, ∀ a ∈ N, x + a + g = x + g + a := fun _ _ _ => by abel
  have hout : ∀ x, x + g - x ∉ N := fun x => by rwa [show x + g - x = g by abel]
  have key := card_sq_mul_sum hC (fun x => x + g) hτ hout
  have hG := sum_flat N (cosetSum N D) b d x₀ hσ hg
  have hH := sum_flat N' (fun u => cosetSum N D (β.symm u)) b d (β x₀) hσ' hN'
  rw [hD.2 g (fun h0 => hg (h0 ▸ N.zero_mem))] at key
  rw [hH, ← hcard, ← hNN, ← hG, ← key]
  ring

end Flat

end Transfer
end SignedDifferenceSets
