module

public import SignedDifferenceSets.RuleQSign
public import SignedDifferenceSets.SliceOrbits
public import SignedDifferenceSets.Iso

/-!
# Rule Q with C73's multipliers (round 4, review R88)

For `p ∥ n`, `p ∥ v = p m` and the sign sum `s` prime to `m`, R-fix (C73,
`Ramified.exists_translate_slices_fixed`) gives, on `G ≅ ZMod p × V`, a translate whose slices are
fixed by every `u ≡ 1 (mod p)` with `u ≡ p^f` on `V` and `u ≡ q^e` for the other primes `q ∣ n`
(prime to `v`). As `u` fixes `ZMod p`, that translate, read back on `G`, is fixed by `x ↦ u x`
(`exists_fixed_of_ramList`). Rules L0 (`not_hasSDS_of_qRamRow`) and L1/L2
(`not_hasSDS_of_signRamRow`) then run with those `u`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace RuleQ

open OrbitSearch IndexQ SliceT

/-- C73's hypotheses for the multipliers `us` on `Grp ms` of order `p m`: `p` prime, `p ∤ m`,
`p ∥ n > 0`, `s² = k + λ (v − 1)` with `s` prime to `m`, and each `u ≡ 1 (mod p)` prime to `p m`,
`u ≡ p^f (mod gcd(m, E))` (`E` the lcm of the factors) and `u ≡ q^e` on every factor for each
other prime `q ∣ n`, `q ∤ p m`. By trial division. -/
def RamList (ms : List ℕ) (p m k : ℕ) (lam : ℤ) (s : ℤ) (us : List ℕ) : Prop :=
  IsPrimeTD p ∧ m % p ≠ 0 ∧ ms.prod = p * m ∧ 0 < (k : ℤ) - lam ∧ ((k : ℤ) - lam) % p = 0 ∧
    ((k : ℤ) - lam) % (p * p) ≠ 0 ∧ s * s = k + lam * (((p * m : ℕ) : ℤ) - 1) ∧
    Int.gcd s m = 1 ∧ (∀ d ∈ ms, ms.foldr Nat.lcm 1 % d = 0) ∧
    ∀ u ∈ us, u % p = 1 ∧ Nat.gcd u (p * m) = 1 ∧
      (∃ f ∈ List.range (p * m),
        u % Nat.gcd m (ms.foldr Nat.lcm 1) = p ^ f % Nat.gcd m (ms.foldr Nat.lcm 1)) ∧
      ∀ q ∈ List.range (((k : ℤ) - lam).toNat + 1), ((k : ℤ) - lam).toNat % q = 0 →
        IsPrimeTD q → q = p ∨ ((p * m) % q ≠ 0 ∧
          ∃ e ∈ List.range (p * m), ∀ d ∈ ms, u % d = q ^ e % d)

instance (ms : List ℕ) (p m k : ℕ) (lam : ℤ) (s : ℤ) (us : List ℕ) :
    Decidable (RamList ms p m k lam s us) := by
  unfold RamList; infer_instance

/-- C73 on a row: some SDS on `Grp ms` (a translate of one, read through `ZMod p × V`) is fixed
by `x ↦ u x` for every `u ∈ us`. -/
theorem exists_fixed_of_ramList {ms : List ℕ} {p m k : ℕ} {lam : ℤ} {s : ℤ} {us : List ℕ}
    (h : RamList ms p m k lam s us) [Fintype (Grp ms)] {D : Grp ms → SignType}
    (hD : IsSDS k lam D) :
    ∃ D' : Grp ms → SignType, IsSDS k lam D' ∧ ∀ u ∈ us, ∀ x, D' (u • x) = D' x := by
  classical
  obtain ⟨hpTD, hpm, hprod, hn, hpn, hpn2, hss, hsm, hE, hus⟩ := h
  have hpp := hpTD.prime
  have : Fact p.Prime := ⟨hpp⟩
  have hp1 : 1 < p := hpp.one_lt
  have hcard : Fintype.card (Grp ms) = p * m := by rw [Grp.card_eq ms, hprod]
  have hpm' : ¬ p ∣ m := fun h => hpm (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨⟨e⟩, hS⟩ := Slice.exists_addEquiv_zmod_prod (G := Grp ms) (p := p) (m := m)
    (by rw [Nat.card_eq_fintype_card, hcard]) hpm'
  set D0 : ZMod p × Slice.killedBy (Grp ms) m → SignType := D ∘ e with hD0def
  have hD0 : IsSDS k lam D0 := hD.comp_addEquiv e
  have hV : Fintype.card (Slice.killedBy (Grp ms) m) = m := by
    rw [← Nat.card_eq_fintype_card, hS]
  have hcardP : Fintype.card (ZMod p × Slice.killedBy (Grp ms) m) = p * m := by
    rw [Fintype.card_prod, ZMod.card, hV]
  have hpnZ : (p : ℤ) ∣ k - lam := Int.dvd_of_emod_eq_zero hpn
  have hpn2Z : ¬ (p : ℤ) ^ 2 ∣ k - lam := fun h => hpn2 (Int.emod_eq_zero_of_dvd (by
    rw [sq] at h; exact h))
  have hnz : (k : ℤ) - lam = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn.le).symm
  have hpos : 0 < ((k : ℤ) - lam).toNat := by omega
  have hpVZ : ¬ (p : ℤ) ∣ Fintype.card (Slice.killedBy (Grp ms) m) := by
    rw [hV]; exact fun h => hpm' (Int.natCast_dvd_natCast.1 h)
  have ha0 := hD0.autocorr
  have hsum0 : (∑ x, (D0 x : ℤ)) ^ 2 = s ^ 2 := by
    rw [sum_sq_of_autocorr ha0, hcardP, sq, hss]
    push_cast
    ring
  have hsV : IsCoprime (∑ x, (D0 x : ℤ)) (Fintype.card (Slice.killedBy (Grp ms) m) : ℤ) := by
    rw [hV]
    have hc : IsCoprime s (m : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 hsm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsum0 with h | h
    · rw [h]; exact hc
    · rw [h]; exact hc.neg_left
  obtain ⟨c, hc⟩ := Ramified.exists_translate_slices_fixed ha0 (by omega) hpnZ hpn2Z hpVZ hsV
  have hlcm : ∀ x : Grp ms, ms.foldr Nat.lcm 1 • x = 0 := fun x => by
    rw [Grp.nsmul_eq_of_mod (b := 0) ms (fun d hd => by rw [hE d hd, Nat.zero_mod]) x,
      zero_nsmul]
  refine ⟨(fun y => D0 (y + ((0 : ZMod p), c))) ∘ e.symm,
    (hD0.translate _).comp_addEquiv e.symm, fun u hu x => ?_⟩
  obtain ⟨hu1, hucop, ⟨f, -, huV⟩, hq⟩ := hus u hu
  have hucopP : Nat.Coprime u (Fintype.card (ZMod p × Slice.killedBy (Grp ms) m)) := by
    rw [hcardP]; exact hucop
  have hu1' : (u : ZMod p) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', hu1, Nat.mod_eq_of_lt hp1]
  have huV' : ∃ f : ℕ, ∀ y : Slice.killedBy (Grp ms) m, u • y = p ^ f • y :=
    ⟨f, fun y => Subtype.ext (by
      simp only [AddSubgroup.coe_nsmul]
      exact nsmul_eq_of_mod_of_nsmul_eq_zero
        (gcd_nsmul_eq_zero (m := m) (x := (y : Grp ms)) y.2 (hlcm y)) huV)⟩
  have hq' : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam → q ≠ p →
      ¬ (q : ℤ) ∣ Fintype.card (ZMod p × Slice.killedBy (Grp ms) m) ∧
        ∃ f : ℕ, ∀ x : ZMod p × Slice.killedBy (Grp ms) m, u • x = q ^ f • x := by
    intro q hq1 hqn hqp
    rw [hnz, Int.natCast_dvd_natCast] at hqn
    rcases hq q (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hpos hqn)))
      (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq1) with h1 | ⟨hqv, e', -, he'⟩
    · exact absurd h1 hqp
    · refine ⟨?_, e', fun x => ?_⟩
      · rw [hcardP]
        exact fun h => hqv (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.1 h))
      · apply e.injective
        rw [map_nsmul, map_nsmul]
        exact Grp.nsmul_eq_of_mod ms he' (e x)
  have hfix := hc u hucopP hu1' huV' hq'
  simp only [Function.comp_apply, map_nsmul]
  set z := e.symm x
  have hz : u • z + ((0 : ZMod p), c) = (z.1, u • z.2 + c) := by
    refine Prod.ext ?_ ?_
    · simp [nsmul_eq_mul, hu1']
    · simp
  have hz' : z + ((0 : ZMod p), c) = (z.1, z.2 + c) := Prod.ext (by simp) (by simp)
  rw [hz, hz']
  exact sign_eq_of_cast_eq (hfix z.1 z.2)

/-- Rule Q, L0, with C73's multipliers. -/
def QRamRow (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (s : ℤ) (us : List ℕ) (g m : ℕ) : Prop :=
  RamList ms p m' k lam s us ∧ qRowCheck ms k lam us g m = true

instance (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (s : ℤ) (us : List ℕ) (g m : ℕ) :
    Decidable (QRamRow ms p m' k lam s us g m) := by
  unfold QRamRow; infer_instance

theorem not_hasSDS_of_qRamRow {ms : List ℕ} {p m' k : ℕ} {lam : ℤ} {s : ℤ} {us : List ℕ}
    {g m : ℕ} (h : QRamRow ms p m' k lam s us g m) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨D', hD', hfix⟩ := exists_fixed_of_ramList h.1 hD
  exact false_of_qRowCheck h.2 hD' hfix

/-- Rule Q with signs, with C73's multipliers. -/
def SignRamRow (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T Wb Wt : ℕ) : Prop :=
  RamList ms p m' k lam s us ∧ signRowCheck ms k lam us g m os s A B T Wb Wt = true

instance (ms : List ℕ) (p m' k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) (os : List Orbit)
    (s : ℤ) (A B T Wb Wt : ℕ) : Decidable (SignRamRow ms p m' k lam us g m os s A B T Wb Wt) := by
  unfold SignRamRow; infer_instance

theorem not_hasSDS_of_signRamRow {ms : List ℕ} {p m' k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    {os : List Orbit} {s : ℤ} {A B T Wb Wt : ℕ}
    (h : SignRamRow ms p m' k lam us g m os s A B T Wb Wt) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨D', hD', hfix⟩ := exists_fixed_of_ramList h.1 hD
  have hq := h.2
  unfold signRowCheck at hq
  split_ifs at hq with hms
  let _ : Indexed (Grp ms) := Grp.indexed ms hms
  exact false_of_signCheck hq hD' hfix

end RuleQ

end SignedDifferenceSets
