module

public import SignedDifferenceSets.ArasuMa

/-!
# P2, general form: the channel of order `p` on a cyclic group (thm. signedam, C88)

`D` an SDS on `ZMod (p w)`, `p` prime, `p ∤ w`, `n = k − λ = p^e`, `n / p ≡ 3 (mod 4)`, and every
`δ ≠ 0` in `ZMod w` with `(p − 1) δ = 0` has an `x` with `4 x = 0` and `x δ` of order `2`. Then
`D` has the shape `X₀ + P A` (`exists_x0`): `A`, `A + X₀` in `{0, ±1}`, `|X₀| ≤ 2`,
`X₀ X₀^(−1) = n`, `p Σ A² + 2 Σ A X₀ = λ`, and `λ ≥ 2 n − 2 w` if `p ≥ 11`.

It is `ArasuMa.exists_x0_of_a1Base` and `two_mul_sub_le` with the certificate `A1Base` built
through `c : ZMod (p w) ≃+* ZMod p × ZMod w` (CRT) from a generator `g` of `(ZMod p)ˣ`:
`t = c⁻¹ (g, 1)`, `t' = c⁻¹ (g⁻¹, 1)`, `K = c⁻¹ (1, 0)`, `b₀ = c⁻¹ (w / (g − 1), 0)`; the twist
condition on `ZMod w` gives `TwistsSeen` with `u_V = c⁻¹ (0, x)`.
-/

@[expose] public section

open Finset SignedDifferenceSets.ArasuMa

namespace SignedDifferenceSets.General

/-- Thm. signedam (C88) as printed, with `t`, `t'`, `K`, `b₀` constructed. -/
theorem exists_x0 {p w e k : ℕ} {lam : ℤ} [NeZero w] [NeZero (p * w)] (hp : p.Prime)
    (hpw : ¬ p ∣ w) (hn : (k : ℤ) - lam = (p : ℤ) ^ e) (h4 : p ^ e / p % 4 = 3)
    (htw : ∀ δ : ZMod w, δ ≠ 0 → (p - 1) • δ = 0 →
      ∃ x : ZMod w, 4 • x = 0 ∧ addOrderOf (x * δ) = 2)
    {D : ZMod (p * w) → SignType} (hD : IsSDS k lam D) :
    ∃ X A : ZMod w → ℤ, (∀ j, (A j = -1 ∨ A j = 0 ∨ A j = 1) ∧
      (A j + X j = -1 ∨ A j + X j = 0 ∨ A j + X j = 1)) ∧ (∀ j, |X j| ≤ 2) ∧
      (∀ g, ∑ j, X j * X (j + g) = if g = 0 then (p : ℤ) ^ e else 0) ∧
      (p : ℤ) * ∑ j, A j * A j + 2 * ∑ j, A j * X j = lam ∧
      (11 ≤ p → 2 * (p : ℤ) ^ e - 2 * w ≤ lam) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hco : Nat.Coprime p w := (Nat.Prime.coprime_iff_not_dvd hp).2 hpw
  have he : 1 ≤ e := by
    rcases e with _ | e
    · rw [pow_zero, Nat.div_eq_of_lt hp.one_lt] at h4; omega
    · omega
  have hp2 : 2 < p := by
    refine lt_of_le_of_ne hp.two_le fun h2 => ?_
    subst h2
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ two_pos] at h4
    rcases j with _ | j
    · simp at h4
    · rw [pow_succ] at h4; omega
  have : Fact (2 < p) := ⟨hp2⟩
  -- a generator `γ` of `(ZMod p)ˣ`: every `a ≠ 0` is `γ^i` with `i < p − 1`
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf γ = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgen : ∀ a : ZMod p, a ≠ 0 → ∃ i < p - 1, (γ : ZMod p) ^ i = a := by
    intro a ha
    have hu : Units.mk0 a ha ∈ Submonoid.powers γ := mem_powers_iff_mem_zpowers.2 (hγ _)
    obtain ⟨i, hi⟩ := hu
    have hi' : γ ^ i = Units.mk0 a ha := hi
    refine ⟨i % orderOf γ, hord ▸ Nat.mod_lt _ (orderOf_pos γ), ?_⟩
    rw [← Units.val_pow_eq_pow_val, pow_mod_orderOf, hi', Units.val_mk0]
  have hg0 : (γ : ZMod p) ≠ 0 := γ.ne_zero
  have hg1 : (γ : ZMod p) - 1 ≠ 0 := by
    intro h1
    obtain ⟨i, -, hi⟩ := hgen (-1) (neg_ne_zero.2 one_ne_zero)
    rw [sub_eq_zero.1 h1, one_pow] at hi
    exact ZMod.neg_one_ne_one hi.symm
  -- CRT: `c : ZMod (p w) ≃+* ZMod p × ZMod w`
  set c := ZMod.chineseRemainder hco
  have hc (x : ℕ) : c x = ((x : ZMod p), (x : ZMod w)) := by rw [map_natCast]; rfl
  have hval (y : ZMod p × ZMod w) : c ((c.symm y).val : ZMod (p * w)) = y := by
    rw [ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
  have hunit {q r : ℕ} (h : Nat.Coprime q r) (x : ZMod r) : (q : ZMod r) * x = 0 ↔ x = 0 :=
    (ZMod.unitOfCoprime q h).isUnit.mul_right_eq_zero
  have hmul (x y : ZMod (p * w)) : x * y = 0 ↔ c x * c y = 0 := by
    rw [← map_mul, map_eq_zero_iff c c.injective]
  have hcard {P : ZMod (p * w) → Prop} [DecidablePred P] {Q : ZMod p × ZMod w → Prop}
      [DecidablePred Q] (hPQ : ∀ z, P z ↔ Q (c z)) :
      (univ.filter P).card = (univ.filter Q).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (c.toEquiv.subtypeEquiv hPQ)
  set t := (c.symm ((γ : ZMod p), 1)).val
  set t' := (c.symm ((γ : ZMod p)⁻¹, 1)).val
  set K := (c.symm (1, 0)).val
  set b0 := (c.symm ((w : ZMod p) / ((γ : ZMod p) - 1), 0)).val
  have htc : c (t : ZMod (p * w)) = ((γ : ZMod p), 1) := hval _
  have ht'c : c (t' : ZMod (p * w)) = ((γ : ZMod p)⁻¹, 1) := hval _
  have hKc : c (K : ZMod (p * w)) = (1, 0) := hval _
  have hbc : c (b0 : ZMod (p * w)) = ((w : ZMod p) / ((γ : ZMod p) - 1), 0) := hval _
  have htt : (t' : ZMod (p * w)) * t = 1 := c.injective (by
    rw [map_mul, ht'c, htc, map_one, Prod.mk_mul_mk, inv_mul_cancel₀ hg0, mul_one]; rfl)
  have hcert : A1Base (p * w) k lam (p ^ e) p w e t t' K b0 := by
    unfold A1Base A1Arith GenV GenP TwistsSeen
    refine ⟨⟨rfl, isPrimeTD_of_prime hp, hco, Nat.pos_of_ne_zero (NeZero.ne w), by
      push_cast; exact hn, rfl, Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega)), h4,
      (ZMod.isUnit_iff_coprime t _).1 (IsUnit.of_mul_eq_one_right _ htt), htt, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact (ZMod.natCast_eq_natCast_iff' t' 1 w).1
        (by rw [Nat.cast_one]; exact congrArg Prod.snd ((hc t').symm.trans ht'c))
    · refine c.injective ?_
      rw [map_pow, htc, map_one, Prod.pow_mk, ZMod.pow_card_sub_one_eq_one hg0, one_pow]; rfl
    · refine c.injective ?_
      rw [map_mul, hKc, hc, map_zero]; ext <;> simp
    · refine c.injective ?_
      rw [map_mul, map_sub, map_one, hKc, hc, map_zero]; ext <;> simp
    · refine c.injective ?_
      rw [map_mul, map_sub, map_one, htc, hc, map_zero]; ext <;> simp
    · refine c.injective ?_
      rw [map_mul, map_sub, map_one, htc, hbc, hc]
      refine Prod.ext ?_ ?_
      · exact mul_div_cancel₀ _ hg1
      · simp
    · intro x hx
      have ha : (c x).1 ≠ 0 := fun h0 => hx (c.injective (by
        rw [map_mul, hc, map_zero]; ext <;> simp [h0]))
      obtain ⟨i, hi, hgi⟩ := hgen _ ha
      refine ⟨i, mem_range.2 hi, c.injective ?_⟩
      rw [map_mul, map_mul, map_pow, htc, hc]
      ext <;> simp [hgi]
    · intro i hi hi0
      have hi' : (i : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => hi0 (Nat.eq_zero_of_dvd_of_lt hd (mem_range.1 hi))
      obtain ⟨l, hl, hgl⟩ := hgen _ hi'
      refine ⟨l, mem_range.2 hl, ?_⟩
      have htp : (t : ZMod p) = γ := congrArg Prod.fst ((hc t).symm.trans htc)
      have h := (ZMod.natCast_eq_natCast_iff' (t ^ l) i p).1 (by rw [Nat.cast_pow, htp, hgl])
      rwa [Nat.mod_eq_of_lt (mem_range.1 hi)] at h
    · refine (hcard (Q := fun y => y.2 = 0) fun z => ?_).trans ?_
      · rw [hmul, hc, Prod.ext_iff]; simp [hunit hco]
      · rw [← Fintype.card_subtype]
        exact (Fintype.card_congr ⟨fun y => y.1.1, fun a => ⟨(a, 0), rfl⟩,
          fun y => Subtype.ext (Prod.ext rfl y.2.symm), fun _ => rfl⟩).trans (ZMod.card p)
    · refine (hcard (Q := fun y => y.1 = 0) fun z => ?_).trans ?_
      · rw [hmul, hc, Prod.ext_iff]; simp [hunit hco.symm]
      · rw [← Fintype.card_subtype]
        exact (Fintype.card_congr ⟨fun y => y.1.2, fun b => ⟨(0, b), rfl⟩,
          fun y => Subtype.ext (Prod.ext y.2.symm rfl), fun _ => rfl⟩).trans (ZMod.card w)
    · intro d hwd hpd hd0
      have h1 : (c d).1 = 0 := by
        have h := congrArg (fun z => (c z).1) hwd
        simp only [map_mul, hc, map_zero, Prod.fst_mul, Prod.fst_zero] at h
        exact (hunit hco.symm _).1 h
      have hδ : (p - 1) • (c d).2 = 0 := by
        have h := congrArg (fun z => (c z).2) hpd
        simp only [map_mul, hc, map_zero, Prod.snd_mul, Prod.snd_zero] at h
        rwa [nsmul_eq_mul]
      have hδ0 : (c d).2 ≠ 0 := fun h0 => hd0 (c.injective (by
        rw [map_zero]; exact Prod.ext h1 h0))
      obtain ⟨x, hx4, hxo⟩ := htw _ hδ0 hδ
      have hx2 : 2 * (x * (c d).2) = 0 := by
        have h := addOrderOf_nsmul_eq_zero (x * (c d).2)
        rwa [hxo, two_nsmul, ← two_mul] at h
      have hx0 : x * (c d).2 ≠ 0 := fun h0 => by rw [h0, addOrderOf_zero] at hxo; omega
      refine ⟨c.symm (0, x), c.injective ?_, c.injective ?_, c.injective ?_, fun h0 => hx0 ?_⟩
      · rw [map_mul, map_ofNat, RingEquiv.apply_symm_apply, map_zero]
        ext <;> simp [← hx4, nsmul_eq_mul]
      · rw [map_mul, hc, RingEquiv.apply_symm_apply, map_zero]; ext <;> simp
      · rw [map_mul, map_mul, map_ofNat, RingEquiv.apply_symm_apply, map_zero]
        ext <;> simp [hx2]
      · have h := congrArg (fun z => (c z).2) h0
        simpa using h
  obtain ⟨X, A, hA, hX2, hX, hcount⟩ := exists_x0_of_a1Base hcert hD
  refine ⟨X, A, hA, hX2, fun g => by rw [hX g, Nat.cast_pow], hcount, fun h11 => ?_⟩
  have h2 := two_mul_sub_le (by omega : 10 ≤ p) A X hA
  have hsq : ∑ j, X j * X j = (p : ℤ) ^ e := by simpa using hX 0
  rwa [hsq, hcount] at h2

end SignedDifferenceSets.General
