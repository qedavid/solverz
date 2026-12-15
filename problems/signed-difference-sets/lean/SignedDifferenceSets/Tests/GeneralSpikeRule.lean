module

public import SignedDifferenceSets.General.SpikeRule
public import SignedDifferenceSets.SpikeRuleRow

/-!
# Tests for prop. spike without `M` (`General/SpikeRule.lean`)

- `exists_nsmul_eq_self_and_zero` on `P = ℤ₁₃`, `Q = ℤ₉`: some `M` acts as `1` and `0`; it fails
  for `ℤ₃` and `ℤ₉` (not coprime: `M y = y` on `ℤ₃` and `M y = 0` on `ℤ₉` need `M ≡ 1` and
  `M ≡ 0 (mod 3)`).
- `SpikeRule.even_of_spikeRow` through `General.SpikeRule.even_of_spike` (`gcd(|P|, |Q|) = 1` in
  place of `M`), and applied to row N13517 (`(234, 116, 16)`, `V = ℤ₁₁₇`, `P = ℤ₁₃`, `Q = ℤ₉`).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.Tests.GeneralSpikeRule

open SignedDifferenceSets.SpikeRule SignedDifferenceSets.KleinTomography
  SignedDifferenceSets.CosetSearch

/-- `M` for `ℤ₁₃` and `ℤ₉`. -/
example : ∃ M : ℕ, (∀ y : ZMod 13, M • y = y) ∧ ∀ y : ZMod 9, M • y = 0 :=
  General.exists_nsmul_eq_self_and_zero (by rw [ZMod.card, ZMod.card]; norm_num)

/-- No such `M` for `ℤ₃` and `ℤ₉`. -/
example : ¬ ∃ M : ℕ, (∀ y : ZMod 3, M • y = y) ∧ ∀ y : ZMod 9, M • y = 0 := by
  rintro ⟨M, h1, h0⟩
  have e1 := h1 1
  have e0 := h0 1
  rw [nsmul_eq_mul, mul_one] at e1 e0
  have a : M % 3 = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' M 1 3).1 (by rw [e1, Nat.cast_one])
    simpa using this
  have b : M % 9 = 0 := by
    have := (ZMod.natCast_eq_natCast_iff' M 0 9).1 (by rw [e0, Nat.cast_zero])
    simpa using this
  omega

/-- `even_of_spikeRow` with `gcd(|P|, |Q|) = 1` for `M` (its `M` facts unused). -/
theorem even_of_spikeRow' {ms ds dp dq as us : List ℕ} {k t cP cQ M : ℕ} {lam s R : ℤ}
    (hds : ∀ d ∈ ds, 0 < d) (hdp : ∀ d ∈ dp, 0 < d) (hdq : ∀ d ∈ dq, 0 < d)
    (hdv : Dvds ds ms) (hP : Dvds dp ds) (hQ : Dvds dq ds) (hF : FormOk 2 as ms)
    (hu : quot ms ds hdv (Grp.ofList ms us) = 0)
    (hεu : form 2 as ms hF (Grp.ofList ms us) = 1) (hrow : CosetRow ms ds 2 k lam t s)
    (hnum : SpikeNum ds dp dq k lam t R cP cQ M) (hspike : spikeOK dp.prod R s cP = true)
    (hPQ : Nat.Coprime dp.prod dq.prod)
    (inst : Fintype (Grp ms)) {D : Grp ms → SignType} (hD : @IsSDS (Grp ms) _ inst k lam D) :
    ∀ x, (2 : ℤ) ∣ twist (form 2 as ms hF) (quot ms ds hdv) D x := by
  obtain ⟨-, hprod, hn0, hcop, htH, hpf, hss⟩ := hrow
  obtain ⟨hcP, hcQ, hpP, hcQp, hcQo, hQo, hQ1, hR, hR2, hcopP, hscP, ht1, htP1, hscQ, -, -⟩ :=
    hnum
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  let _ : Fintype (Grp dp) := Grp.fintype dp hdp
  let _ : Fintype (Grp dq) := Grp.fintype dq hdq
  have hcard : Fintype.card (Grp ms) = 2 * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  have hnn : ((k : ℤ) - lam) = (((k : ℤ) - lam).toNat : ℤ) := (Int.toNat_of_nonneg hn0.le).symm
  have hn0' : 0 < ((k : ℤ) - lam).toNat := by omega
  have hR0 : R ≠ 0 := by
    rintro rfl
    omega
  refine General.SpikeRule.even_of_spike hD (quot ms ds hdv) (quot_surjective ms ds hdv) hcard
    (form 2 as ms hF)
    hu hεu hn0.ne' (by rw [hnn, Grp.card_eq]; exact Nat.isCoprime_iff_coprime.2 hcop)
    (by rw [Grp.card_eq]; exact htH) (fun p hp hpn => ?_) (quot ds dp hP)
    (quot_surjective ds dp hP) (quot ds dq hQ) (quot_surjective ds dq hQ)
    (by rw [Grp.card_eq, Grp.card_eq]; exact hcP) (by rw [Grp.card_eq, Grp.card_eq]; exact hcQ)
    (by rw [Grp.card_eq]; exact hpP.prime) hcQp.prime (Nat.odd_iff.2 hcQo)
    (by rw [Grp.card_eq]; exact Nat.odd_iff.2 hQo) (Grp.exists_ne_zero dq hQ1)
    (by rw [Grp.card_eq, Grp.card_eq]; exact hPQ) hR
    (Int.dvd_of_emod_eq_zero hR2) (fun p hp hpR => ?_) ?_ (fun y hy => ?_) ?_
    (by rw [hss, Grp.card_eq, hprod]; push_cast; ring)
    (by rw [Grp.card_eq]; exact hspike)
  · rw [hnn] at hpn
    have hpn' : p ∣ ((k : ℤ) - lam).toNat := by exact_mod_cast hpn
    obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn0' hpn')))
      (Nat.mod_eq_zero_of_dvd hpn') (isPrimeTD_of_prime hp)
    exact ⟨f, Grp.nsmul_eq_of_mod ds hf⟩
  · have hpR : p ∣ R.natAbs := Int.natCast_dvd.1 hpR
    obtain ⟨i, -, hi, hpi⟩ := hscP p
      (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd (Int.natAbs_pos.2 hR0) hpR)))
      (Nat.mod_eq_zero_of_dvd hpR) (isPrimeTD_of_prime hp)
    exact ⟨i, hi, neg_of_add_one_dvd hpi⟩
  · rw [Grp.card_eq, Int.isCoprime_iff_gcd_eq_one]
    exact hcopP
  · have hinj : Function.Injective fun y : Grp dp => (t - 1) • y := by
      simpa only [natCast_zsmul] using
        zsmul_injective_of_isCoprime (G := Grp dp) (z := ((t - 1 : ℕ) : ℤ))
          (by rw [Grp.card_eq]; exact Nat.isCoprime_iff_coprime.2 htP1)
    refine hinj (?_ : (t - 1) • y = (t - 1) • 0)
    rw [smul_zero]
    have e : t • y = (t - 1) • y + y := by
      rw [← succ_nsmul, Nat.sub_add_cancel ht1]
    rw [e] at hy
    exact add_eq_right.1 hy
  · obtain ⟨i, -, hi, h2⟩ := hscQ
    exact ⟨i, hi, neg_of_add_one_dvd h2⟩

/-- Row N13517: every fibre over `ℤ₁₁₇` of an SDS `(234, 116, 16)` on `ℤ₂₃₄` is even. -/
example (inst : Fintype (Grp [234])) (D : Grp [234] → SignType)
    (hD : @IsSDS (Grp [234]) _ inst 116 16 D) : True := by
  have := even_of_spikeRow' (ms := [234]) (ds := [117]) (dp := [13]) (dq := [9])
    (as := [1]) (us := [117]) (k := 116) (t := 8) (cP := 9) (cQ := 13)
    (M := 27) (lam := 16) (s := 62) (R := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) inst hD
  trivial

end SignedDifferenceSets.Tests.GeneralSpikeRule
