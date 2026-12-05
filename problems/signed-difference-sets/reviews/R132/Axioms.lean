import SignedDifferenceSets.JohnsonARows.Part01

/-! R132: axioms of C116 and N31416; `Statement.lean`'s definitions copied verbatim; the remark's
integer-t form of Theorem A (a) derived from the Lean theorem. -/

open SignedDifferenceSets

namespace R132

/-- Verbatim copy of `Statement.lean`'s `IsSDS`. -/
def IsSDS' {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (lam : ℤ) (D : G → SignType) :
    Prop :=
  (Finset.univ.filter fun x => D x ≠ 0).card = k ∧
    ∀ g : G, g ≠ 0 → ∑ x, ((D x : ℤ) * (D (x + g) : ℤ)) = lam

/-- Verbatim copy of `Statement.lean`'s `HasSDS`. -/
def HasSDS' (G : Type*) [AddCommGroup G] [Fintype G] (k : ℕ) (lam : ℤ) : Prop :=
  ∃ D : G → SignType, IsSDS' k lam D

theorem n31416 : ¬ HasSDS' (ZMod 341) 21 1 :=
  fun ⟨D, hD⟩ => JohnsonARows.n31416_not_hasSDS ⟨D, hD⟩

/-- The remark's form: an integer `t` prime to `v` with `M_t > β` is a multiplier. -/
theorem remark_int {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ}
    {D : G → SignType} (hD : IsSDS k lam D) {t : ℤ} (htv : IsCoprime t (Fintype.card G : ℤ))
    (hM : JohnsonA.beta (Fintype.card G) k lam (∑ x, (D x : ℤ)) <
      JohnsonA.johnsonM (Fintype.card G) (AddMonoid.exponent G) ((k : ℤ) - lam).toNat t) :
    ∃ g : G, ∀ x, D x = D (t • x - g) := by
  classical
  have hv0 : (0 : ℤ) < (Fintype.card G : ℤ) := by exact_mod_cast Fintype.card_pos
  set t' : ℕ := (t % (Fintype.card G : ℤ)).toNat with ht'
  have ht'z : ((t' : ℕ) : ℤ) = t % (Fintype.card G : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hv0.ne')
  have hsmul : ∀ x : G, t • x = t' • x := by
    intro x
    rw [← natCast_zsmul, ht'z]
    refine zsmul_eq_zsmul_iff_modEq.2 ?_
    have hd : ((addOrderOf x : ℕ) : ℤ) ∣ (Fintype.card G : ℤ) := by
      exact_mod_cast addOrderOf_dvd_card
    exact ((Int.mod_modEq t _).symm).of_dvd hd
  have hcop : IsCoprime ((t' : ℕ) : ℤ) (Fintype.card G : ℤ) := by
    obtain ⟨a, b, hab⟩ := htv
    refine ⟨a, b + a * (t / (Fintype.card G : ℤ)), ?_⟩
    rw [ht'z]
    have := Int.emod_def t (Fintype.card G : ℤ)
    linear_combination hab + a * this
  have hcast : ∀ m : ℕ, m ∣ Fintype.card G → ((t : ℤ) : ZMod m) = (((t' : ℕ) : ℤ) : ZMod m) := by
    intro m hm
    rw [ht'z]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).2
      (((Int.mod_modEq t _).symm).of_dvd (Int.natCast_dvd_natCast.2 hm))
  have hev : AddMonoid.exponent G ∣ Fintype.card G :=
    AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => card_nsmul_eq_zero
  have hM' : JohnsonA.johnsonM (Fintype.card G) (AddMonoid.exponent G) ((k : ℤ) - lam).toNat t =
      JohnsonA.johnsonM (Fintype.card G) (AddMonoid.exponent G) ((k : ℤ) - lam).toNat
        ((t' : ℕ) : ℤ) := by
    unfold JohnsonA.johnsonM
    refine Finset.prod_congr (Finset.filter_congr fun q _ => ?_) fun _ _ => rfl
    unfold JohnsonA.IsGood
    rw [hcast _ ((Nat.ordCompl_dvd _ _).trans hev)]
  obtain ⟨⟨g, -, hg⟩, -⟩ := JohnsonA.IsSDS.exists_fixed_of_johnsonM hD (t := t')
    (Nat.isCoprime_iff_coprime.1 hcop) (by rw [← hM']; exact hM)
  exact ⟨g, fun x => by rw [hsmul]; exact hg x⟩

end R132

#print axioms SignedDifferenceSets.JohnsonARows.n31416_not_hasSDS
#print axioms SignedDifferenceSets.JohnsonA.IsSDS.exists_fixed_of_johnsonM
#print axioms R132.n31416
#print axioms R132.remark_int
#check @SignedDifferenceSets.JohnsonARows.n31416_not_hasSDS
