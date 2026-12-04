module

public import SignedDifferenceSets.General.Sylow

/-!
# P2, general form: the Sylow theorem for every `p`-group quotient (C22)

`Sylow.lean` states Thm. sylow for quotients `Grp ds = ZMod d₁ × ⋯ × ZMod d_l`; here any finite
abelian `p`-group `H` is identified with such a product (`exists_addEquiv_grp`, from Mathlib's
structure theorem), which gives the paper's statements for every quotient `φ : G → H`:
`sylow_odd_quot`, `sylow_two_dvd_quot`, `sylow_two_not_dvd_quot`, and `exists_sq_of_two_quot`
(`p = 2`, `t ≥ 1`: `n = m²`).
-/

@[expose] public section

namespace SignedDifferenceSets.General

/-- `∏_{j < m} ZMod (f j) ≃+ Grp [f 0, …, f (m − 1)]`. -/
theorem nonempty_pi_addEquiv_grp : ∀ (m : ℕ) (f : Fin m → ℕ),
    Nonempty ((∀ j, ZMod (f j)) ≃+ Grp (List.ofFn f))
  | 0, f => by
    rw [List.ofFn_zero]
    exact ⟨AddEquiv.ofUnique⟩
  | 1, f => by
    rw [List.ofFn_succ, List.ofFn_zero]
    exact ⟨AddEquiv.piUnique fun j => ZMod (f j)⟩
  | m + 2, f => by
    obtain ⟨e⟩ := nonempty_pi_addEquiv_grp (m + 1) fun j => f j.succ
    rw [List.ofFn_succ] at e
    rw [List.ofFn_succ, List.ofFn_succ]
    let c : (∀ j, ZMod (f j)) ≃+ ZMod (f 0) × ∀ j : Fin (m + 1), ZMod (f j.succ) :=
      { (Fin.consEquiv fun j => ZMod (f j)).symm with map_add' := fun _ _ => rfl }
    exact ⟨c.trans (AddEquiv.prodCongr (AddEquiv.refl _) e)⟩

/-- Every finite abelian group is some `Grp ds` with every `d ∈ ds` a divisor `> 1` of `|H|`. -/
theorem exists_addEquiv_grp (H : Type*) [AddCommGroup H] [Fintype H] :
    ∃ ds : List ℕ, (∀ d ∈ ds, 1 < d ∧ d ∣ Fintype.card H) ∧ Nonempty (H ≃+ Grp ds) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' H
  let eF := Fintype.equivFin ι
  have hpos (i : ι) : NeZero (n i) := ⟨by have := hn i; omega⟩
  let e1 : H ≃+ ∀ i, ZMod (n i) :=
    e.trans (DirectSum.linearEquivFunOnFintype ℤ ι fun i => ZMod (n i)).toAddEquiv
  let e2 : (∀ i, ZMod (n i)) ≃+ ∀ j, ZMod (n (eF.symm j)) :=
    (RingEquiv.piCongrLeft' (fun i => ZMod (n i)) eF).toAddEquiv
  obtain ⟨e3⟩ := nonempty_pi_addEquiv_grp (Fintype.card ι) fun j => n (eF.symm j)
  refine ⟨List.ofFn fun j => n (eF.symm j), fun d hd => ?_, ⟨(e1.trans e2).trans e3⟩⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hd
  refine ⟨hn _, ?_⟩
  have hcard : Fintype.card H = ∏ i, n i := by
    rw [Fintype.card_congr e1.toEquiv, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ => ZMod.card (n i)
  rw [hcard]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- A `p`-group of order `p^t` as `Grp ds` with every `d = p^a`, `a ≤ t`. -/
theorem exists_grp_of_pGroup {p : ℕ} (hp : p.Prime) (H : Type*) [AddCommGroup H] [Fintype H]
    {t : ℕ} (ht : Fintype.card H = p ^ t) :
    ∃ ds : List ℕ, ∃ _ : Fintype (Grp ds), (∀ d ∈ ds, ∃ a, a ≤ t + 1 ∧ d = p ^ a) ∧
      Fintype.card (Grp ds) = p ^ t ∧ Nonempty (H ≃+ Grp ds) := by
  obtain ⟨ds, hds, ⟨e⟩⟩ := exists_addEquiv_grp H
  let inst : Fintype (Grp ds) := Grp.fintype ds fun d hd => by have := (hds d hd).1; omega
  refine ⟨ds, inst, fun d hd => ?_, by rw [← ht]; exact (Fintype.card_congr e.toEquiv).symm, ⟨e⟩⟩
  have h := (hds d hd).2
  rw [ht] at h
  obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hp).1 h
  exact ⟨a, by omega, rfl⟩

/-- Thm. sylow (1) (C22) for any quotient `H` of order `p^t`, `p` odd, `p^e ∣ n`:
`p^min(t, ⌈e/2⌉) ∣ s`. -/
theorem sylow_odd_quot (hD : IsSDS k lam D) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {H : Type*} [AddCommGroup H] [Fintype H] (φ : G →+ H) (hφ : Function.Surjective φ)
    {t e : ℕ} (ht : Fintype.card H = p ^ t) (hn : (p : ℤ) ^ e ∣ (k : ℤ) - lam) :
    (p : ℤ) ^ min t ((e + 1) / 2) ∣ ∑ x, (D x : ℤ) := by
  obtain ⟨ds, _, hds, hcard, ⟨eq⟩⟩ := exists_grp_of_pGroup hp H ht
  exact sylow_odd hD hp hp2 ds hds (eq.toAddMonoidHom.comp φ) (eq.surjective.comp hφ) hcard hn

/-- Thm. sylow (2), divisibility, for any quotient `H` of order `2^t`. -/
theorem sylow_two_dvd_quot (hD : IsSDS k lam D) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) {t : ℕ} (ht : Fintype.card H = 2 ^ t) {m : ℤ}
    (hm : (k : ℤ) - lam = m ^ 2) {w : ℕ} (hw : (2 : ℤ) ^ w ∣ m) :
    (2 : ℤ) ^ min t w ∣ ∑ x, (D x : ℤ) := by
  obtain ⟨ds, _, hds, hcard, ⟨eq⟩⟩ := exists_grp_of_pGroup Nat.prime_two H ht
  exact sylow_two_dvd hD ds hds (eq.toAddMonoidHom.comp φ) (eq.surjective.comp hφ) hcard hm hw

/-- Thm. sylow (2), the equality, for any quotient `H` of order `2^t`: `w = v₂(m) < t` gives
`2^(w+1) ∤ s`. -/
theorem sylow_two_not_dvd_quot (hD : IsSDS k lam D) {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) {t : ℕ} (ht : Fintype.card H = 2 ^ t) {m : ℤ}
    (hm : (k : ℤ) - lam = m ^ 2) {w : ℕ} (hw : (2 : ℤ) ^ w ∣ m)
    (hw1 : ¬ (2 : ℤ) ^ (w + 1) ∣ m) (hwt : w < t) :
    ¬ (2 : ℤ) ^ (w + 1) ∣ ∑ x, (D x : ℤ) := by
  obtain ⟨ds, _, hds, hcard, ⟨eq⟩⟩ := exists_grp_of_pGroup Nat.prime_two H ht
  exact sylow_two_not_dvd hD ds hds (eq.toAddMonoidHom.comp φ) (eq.surjective.comp hφ) hcard hm
    hw hw1 hwt

/-- Thm. sylow (2), first claim: a quotient of order `2^t`, `t ≥ 1`, makes `n` a square. -/
theorem exists_sq_of_two_quot (hD : IsSDS k lam D) {H : Type*}
    [AddCommGroup H] [Fintype H] (φ : G →+ H) (hφ : Function.Surjective φ) {t : ℕ}
    (ht : Fintype.card H = 2 ^ t) (ht1 : 1 ≤ t) : ∃ m : ℤ, (k : ℤ) - lam = m ^ 2 := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' H
  have hpos (i : ι) : NeZero (n i) := ⟨by have := hn i; omega⟩
  let e1 : H ≃+ ∀ i, ZMod (n i) :=
    e.trans (DirectSum.linearEquivFunOnFintype ℤ ι fun i => ZMod (n i)).toAddEquiv
  have hcard : 2 ^ t = ∏ i, n i := by
    rw [← ht, Fintype.card_congr e1.toEquiv, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ => ZMod.card (n i)
  -- some factor is `> 1`, hence even
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    rw [Finset.univ_eq_empty, Finset.prod_empty] at hcard
    have : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
    omega
  have h2 : 2 ∣ n i₀ := by
    have hd : n i₀ ∣ 2 ^ t := hcard ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have h1 := hn i₀
    rw [ha] at h1 ⊢
    exact dvd_pow_self 2 (by rintro rfl; simp at h1)
  let π : H →+ ZMod 2 := ((ZMod.castHom h2 (ZMod 2)).toAddMonoidHom.comp
    (Pi.evalAddMonoidHom (fun i => ZMod (n i)) i₀)).comp e1.toAddMonoidHom
  have hπ : Function.Surjective π := by
    intro z
    refine ⟨e1.symm (Pi.single i₀ (z.val : ZMod (n i₀))), ?_⟩
    simp only [π, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply,
      Pi.evalAddMonoidHom_apply, Pi.single_eq_same, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, map_natCast, ZMod.natCast_zmod_val]
  exact IsSDS.exists_sq_of_surjective_two hD (π.comp φ) (hπ.comp hφ)

end SignedDifferenceSets.General
