module

public import SignedDifferenceSets.General.Ma

/-!
# `p ∣ λ` for a cyclic Sylow `p`-subgroup

The special case of Prop. `prop:maedge` (`General.ma_dvd_lam_mul`) after it in P2: if `G` has
order `p^j m` with `p ∤ m`, `j ≥ 2`, an element of order `p^j` (its Sylow `p`-subgroup is cyclic
of order `p^j`) and `p² ∣ n`, then `p ∣ λ` (`IsSDS.prime_dvd_lam_of_cyclic_sylow`). The quotient is
`H = ZMod (p^j)`, with fibres of size `m` (`exists_surjective_zmod`).
-/

@[expose] public section

namespace SignedDifferenceSets.General

variable {G : Type} [AddCommGroup G] [Fintype G] {p j m : ℕ}

/-- In a group of order `p^j m`, `p ∤ m`, an element `g` of order `p^j` generates every `y`
with `p^j • y = 0`. -/
theorem mem_zmultiples_of_nsmul_eq_zero (hp : p.Prime) (hcard : Fintype.card G = p ^ j * m)
    (hm : ¬ p ∣ m) {g : G} (hg : addOrderOf g = p ^ j) {y : G} (hy : p ^ j • y = 0) :
    y ∈ AddSubgroup.zmultiples g := by
  set S := AddSubgroup.zmultiples g
  have hS : Nat.card S = p ^ j := by rw [Nat.card_zmultiples, hg]
  have hQ : Nat.card (G ⧸ S) = m := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
    rw [Nat.card_eq_fintype_card, hcard, hS, mul_comm] at h
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j) h).symm
  have h1 : p ^ j • (y : G ⧸ S) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, hy, QuotientAddGroup.mk_zero]
  have h2 : m • (y : G ⧸ S) = 0 := by
    rw [← hQ]
    exact card_nsmul_eq_zero'
  have hcop : Nat.Coprime (p ^ j) m :=
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have h3 : addOrderOf (y : G ⧸ S) = 1 := by
    have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)
    rwa [hcop.gcd_eq_one, Nat.dvd_one] at this
  rwa [AddMonoid.addOrderOf_eq_one_iff, QuotientAddGroup.eq_zero_iff] at h3

/-- A group of order `p^j m`, `p ∤ m`, with an element of order `p^j` maps onto `ZMod (p^j)`. -/
theorem exists_surjective_zmod (hp : p.Prime) (hcard : Fintype.card G = p ^ j * m)
    (hm : ¬ p ∣ m) {g : G} (hg : addOrderOf g = p ^ j) :
    ∃ ψ : G →+ ZMod (p ^ j), Function.Surjective ψ := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set S := AddSubgroup.zmultiples g
  have hS : Nat.card S = p ^ j := by rw [Nat.card_zmultiples, hg]
  set g' : S := ⟨g, AddSubgroup.mem_zmultiples g⟩
  have hgen : ∀ x : S, x ∈ AddSubgroup.zmultiples g' := by
    rintro ⟨y, k, rfl⟩
    exact ⟨k, Subtype.ext (by simp [g'])⟩
  set e : S ≃+ ZMod (p ^ j) := (zmodAddEquivOfGenerator hgen hS).symm
  have he : e g' = 1 := zmodAddEquivOfGenerator_symm_apply_generator hgen hS
  have hmS : ∀ x : G, (nsmulAddMonoidHom m : G →+ G) x ∈ S := fun x => by
    refine mem_zmultiples_of_nsmul_eq_zero hp hcard hm hg ?_
    change p ^ j • m • x = 0
    rw [← mul_nsmul', ← hcard, card_nsmul_eq_zero]
  set π : G →+ S := AddMonoidHom.codRestrict (nsmulAddMonoidHom m) S hmS
  set m' : ZMod (p ^ j) := (m : ZMod (p ^ j))⁻¹
  have hm' : (m : ZMod (p ^ j)) * m' = 1 :=
    ZMod.coe_mul_inv_eq_one m
      (Nat.Coprime.pow_right j ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm)
  set ψ : G →+ ZMod (p ^ j) := (AddMonoidHom.mulLeft m').comp (e.toAddMonoidHom.comp π)
  have hψ : ψ g = 1 := by
    have hπ : π g = m • g' := Subtype.ext (by simp [π, g'])
    simp only [ψ, AddMonoidHom.comp_apply, hπ, AddEquiv.coe_toAddMonoidHom, map_nsmul, he,
      AddMonoidHom.coe_mulLeft, nsmul_eq_mul, mul_one]
    rw [mul_comm, hm']
  refine ⟨ψ, fun z => ⟨z.val • g, ?_⟩⟩
  rw [map_nsmul, hψ, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- `p ∣ λ` if the Sylow `p`-subgroup of `G` is cyclic of order `p^j ≥ p²` (`|G| = p^j m`,
`p ∤ m`, an element of order `p^j`) and `p² ∣ n`. -/
theorem IsSDS.prime_dvd_lam_of_cyclic_sylow {k : ℕ} {lam : ℤ} {D : G → SignType}
    (hp : p.Prime) (hD : IsSDS k lam D) (hj : 2 ≤ j) (hcard : Fintype.card G = p ^ j * m)
    (hm : ¬ p ∣ m) (hg : ∃ g : G, addOrderOf g = p ^ j) (hn : (p : ℤ) ^ 2 ∣ (k : ℤ) - lam) :
    (p : ℤ) ∣ lam := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := hg
  obtain ⟨ψ, hψ⟩ := exists_surjective_zmod hp hcard hm hg
  obtain ⟨J, rfl⟩ : ∃ J, j = J + 1 := ⟨j - 1, by omega⟩
  have : NeZero (p ^ J * p) := ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero⟩
  have : Fact (1 < p ^ J) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  set ε : ZMod (p ^ (J + 1)) ≃+* ZMod (p ^ J * p) := ZMod.ringEquivCongr (pow_succ p J)
  set φ : G →+ ZMod (p ^ J * p) × Unit :=
    AddMonoidHom.prod (ε.toAddEquiv.toAddMonoidHom.comp ψ) 0
  have hφ : Function.Surjective φ := by
    rintro ⟨z, u⟩
    obtain ⟨x, hx⟩ := hψ (ε.symm z)
    refine ⟨x, Prod.ext ?_ (Subsingleton.elim _ _)⟩
    simp [φ, hx]
  have hcard' : Fintype.card G = m * Fintype.card (ZMod (p ^ J * p) × Unit) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_unit, hcard, pow_succ]
    ring
  have h1 : ((1 : ZMod (p ^ J)), ()) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have hdvd := ma_dvd_lam_mul (K := Unit) (i := 1) (e := 2) (b := 1) hφ hcard' one_pos
    (fun _ => Subsingleton.elim _ _) hn le_rfl one_pos hD h1
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h | h
  · exact h
  · exact absurd (Int.natCast_dvd_natCast.mp h) hm

end SignedDifferenceSets.General
