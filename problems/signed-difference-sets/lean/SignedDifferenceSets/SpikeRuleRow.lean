module

public import SignedDifferenceSets.SpikeRule

/-!
# The spike rule's even branch and its rows (review R94)

With every fibre of `ψ` even (`even_of_spike`), `X = contract ψ D ∈ {0, ±2}` and
`W = twist ε ψ D ∈ {0, ±2}`:
- `2 |Σ X| ≤ Σ X² = k + λ` (`false_of_even_sum`);
- `T = W / 2` meets `VecDemands 1 (n/4) 0 (n/4)` with `Σ T = ±√n/2`; when `n/4 = p^e` the coset
  search `Halving.halfCheck` with the multiplier `p` rules it out (`false_of_even_noT`);
- `X / 2` is an SDS `((k + λ)/4, λ/2)` on `V` (`hasSDS_of_even`).
`SpikeRow` collects the hypotheses of `even_of_spike` on the table's groups (`Grp ms → Grp ds`,
`P = Grp dp`, `Q = Grp dq`, componentwise `ds = dp · dq` coprime), all by `decide`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace SpikeRule

open KleinTomography CosetSearch

/-! ### The even branch -/

section Even

variable {G V : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]
  [DecidableEq V] {k : ℕ} {lam : ℤ} {D : G → SignType}

theorem eq_two_mul_of_even {a b : ℤ} (hab : (a : ZMod 2) = (b : ZMod 2)) (hb : (2 : ℤ) ∣ b)
    (h1 : |a + b| ≤ 2) (h2 : |a - b| ≤ 2) :
    (2 : ℤ) ∣ a ∧ (a / 2 = -1 ∨ a / 2 = 0 ∨ a / 2 = 1) ∧ (b / 2 = -1 ∨ b / 2 = 0 ∨ b / 2 = 1) := by
  have ha : (2 : ℤ) ∣ a := by
    have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).2 (by exact_mod_cast hb)
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).1 (hab.trans hb')
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  rw [abs_le] at h1 h2
  refine ⟨⟨a', rfl⟩, ?_, ?_⟩ <;> simp only [Int.mul_ediv_cancel_left _ two_ne_zero] <;> omega

/-- With every fibre even, `4 (Σ X)² ≤ (k + λ)²`. -/
theorem false_of_even_sum (hD : IsSDS k lam D) (ψ : G →+ V) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card V) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0)
    (hεu : ε u = 1) (hev : ∀ x, (2 : ℤ) ∣ twist ε ψ D x)
    (hlt : ((k : ℤ) + lam) ^ 2 < 4 * (k + lam * (2 * Fintype.card V - 1))) : False := by
  classical
  have hcol := col_facts ψ hψ hcard ε hu hεu D
  have hx : ∀ x, 2 * |contract ψ D x| = contract ψ D x * contract ψ D x := by
    intro x
    obtain ⟨⟨a, ha⟩, hv, -⟩ := eq_two_mul_of_even (hcol x).1 (hev x) (hcol x).2.1 (hcol x).2.2
    rw [ha, Int.mul_ediv_cancel_left _ two_ne_zero] at hv
    rw [ha]
    rcases hv with h | h | h <;> subst h <;> norm_num
  have hsq : ∑ x, contract ψ D x * contract ψ D x = k + lam := by
    rw [hD.contract_sq ψ, card_fibre_eq hψ hcard 0]
    norm_num
  have habs : 2 * ∑ x, |contract ψ D x| = k + lam := by
    rw [mul_sum, sum_congr rfl fun x _ => hx x, hsq]
  have hs := hD.sum_contract_sq ψ hψ hcard
  have hle : |∑ x, contract ψ D x| ≤ ∑ x, |contract ψ D x| := abs_sum_le_sum_abs _ _
  have h0 : 0 ≤ |∑ x, contract ψ D x| := abs_nonneg _
  have h2 : (∑ x, contract ψ D x) ^ 2 = |∑ x, contract ψ D x| ^ 2 := (sq_abs _).symm
  push_cast at hs
  nlinarith

/-- With every fibre even, `T = W / 2` meets `VecDemands 1 m 0 m` (`4 m = n`), `Σ T = ±s₂`. -/
theorem false_of_even_noT [Indexed V] (hD : IsSDS k lam D) (ψ : G →+ V)
    (hψ : Function.Surjective ψ) (hcard : Fintype.card G = 2 * Fintype.card V)
    (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0) (hεu : ε u = 1)
    (hev : ∀ x, (2 : ℤ) ∣ twist ε ψ D x) {m : ℤ} (hm : 4 * m = (k : ℤ) - lam) {p e : ℕ}
    (hp : p.Prime) (hpV : Nat.Coprime p (Fintype.card V)) (hpe : m = (p : ℤ) ^ e) {s₂ : ℤ}
    (hs₂ : s₂ * s₂ = m)
    (h : Halving.halfCheck (Indexed.size V) (Indexed.addIdx V) 1 m 0 m p s₂ = true) :
    False := by
  classical
  have hcol := col_facts ψ hψ hcard ε hu hεu D
  set T : V → ℤ := fun x => twist ε ψ D x / 2 with hT
  have hWT : ∀ x, twist ε ψ D x = 2 * T x := fun x => (Int.mul_ediv_cancel' (hev x)).symm
  have hTv : ∀ x, T x = -1 ∨ T x = 0 ∨ T x = 1 := fun x =>
    (eq_two_mul_of_even (hcol x).1 (hev x) (hcol x).2.1 (hcol x).2.2).2.2
  have hTabs : ∀ x, |T x| = T x * T x := fun x => by
    rcases hTv x with h | h | h <;> rw [h] <;> norm_num
  have hsq : ∑ x, T x * T x = m := by
    have := twist_sq_of_isSDS hD ε ψ hu hεu
    simp only [hWT] at this
    have e : ∑ x, 2 * T x * (2 * T x) = 4 * ∑ x, T x * T x := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    linarith
  have hd : VecDemands 1 m 0 m T := by
    refine ⟨fun x => ?_, hsq, fun g hg => ?_, ?_, ?_⟩
    · rcases hTv x with h | h | h <;> rw [h] <;> norm_num
    · have := twist_autocorr_of_isSDS hD ε ψ hu hεu g
      rw [ite_eq_right hg] at this
      simp only [hWT] at this
      have e : ∑ x, 2 * T x * (2 * T (x + g)) = 4 * ∑ x, T x * T (x + g) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      linarith
    · rw [sum_congr rfl fun x _ => hTabs x, hsq]
    · rw [sum_congr rfl fun x _ => hTabs x, hsq, sub_self]; rfl
  have hsum : (∑ x, T x) * (∑ x, T x) = s₂ * s₂ := by
    have := twist_sum_sq_of_isSDS hD ε ψ hu hεu
    rw [sum_congr rfl fun x _ => hWT x, ← mul_sum] at this
    linarith
  exact Halving.false_of_halfCheck_mult hp hpV (by rw [sub_zero, hpe]) h hd
    (mul_self_eq_mul_self_iff.1 hsum)

/-- With every fibre even, `X / 2` is an SDS `((k + λ)/4, λ/2)` on `V`. -/
theorem hasSDS_of_even (hD : IsSDS k lam D) (ψ : G →+ V) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card V) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0)
    (hεu : ε u = 1) (hev : ∀ x, (2 : ℤ) ∣ twist ε ψ D x) {kZ : ℕ} {lamZ : ℤ}
    (hk : 4 * (kZ : ℤ) = k + lam) (hl : 2 * lamZ = lam) : HasSDS V kZ lamZ := by
  classical
  have hcol := col_facts ψ hψ hcard ε hu hεu D
  set Z : V → ℤ := fun x => contract ψ D x / 2 with hZ
  have hev2 := fun x => eq_two_mul_of_even (hcol x).1 (hev x) (hcol x).2.1 (hcol x).2.2
  have hXZ : ∀ x, contract ψ D x = 2 * Z x := fun x =>
    (Int.mul_ediv_cancel' (hev2 x).1).symm
  refine ⟨fun x => SignType.sign (Z x), ?_, fun g hg => ?_⟩
  · have hs : ∀ x, ((SignType.sign (Z x) : SignType) : ℤ) = Z x := fun x => by
      rcases (hev2 x).2.1 with h | h | h <;> simp only [hZ] at h ⊢ <;> rw [h] <;> decide
    have hc : (((univ.filter fun x => SignType.sign (Z x) ≠ 0).card : ℕ) : ℤ) =
        ∑ x, Z x * Z x := by
      rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      rcases (hev2 x).2.1 with h | h | h <;> simp only [hZ] at h ⊢ <;> rw [h] <;> decide
    have hsq : ∑ x, contract ψ D x * contract ψ D x = k + lam := by
      rw [hD.contract_sq ψ, card_fibre_eq hψ hcard 0]
      norm_num
    have e : ∑ x, contract ψ D x * contract ψ D x = 4 * ∑ x, Z x * Z x := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [hXZ]; ring
    have : (((univ.filter fun x => SignType.sign (Z x) ≠ 0).card : ℕ) : ℤ) = kZ := by
      rw [hc]; linarith
    exact_mod_cast this
  · have hs : ∀ x, ((SignType.sign (Z x) : SignType) : ℤ) = Z x := fun x => by
      rcases (hev2 x).2.1 with h | h | h <;> simp only [hZ] at h ⊢ <;> rw [h] <;> decide
    simp only [hs]
    have ha := hD.contract_autocorr ψ g hg
    rw [card_fibre_eq hψ hcard g] at ha
    have e : ∑ x, contract ψ D x * contract ψ D (x + g) = 4 * ∑ x, Z x * Z (x + g) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [hXZ, hXZ]; ring
    push_cast at ha
    linarith

end Even

/-! ### Rows on the table's groups -/

/-- The arithmetic of `even_of_spike` on `V = Grp ds`, `P = Grp dp` (`|P|` prime), `Q = Grp dq`:
`R² = n`, `R` even and prime to `|P|`, every prime of `R` self-conjugate on `P` (`p^i ≡ −1`),
`t − 1` prime to `|P|`, `2` self-conjugate on `Q`, `M ≡ 1` on `P` and `≡ 0` on `Q`, `|ker πQ| = cQ`
prime and odd, `|Q|` odd. All by trial division, for `decide +kernel`. -/
def SpikeNum (ds dp dq : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (R : ℤ) (cP cQ M : ℕ) : Prop :=
  ds.prod = cP * dp.prod ∧ ds.prod = cQ * dq.prod ∧ IsPrimeTD dp.prod ∧ IsPrimeTD cQ ∧
    cQ % 2 = 1 ∧ dq.prod % 2 = 1 ∧ 1 < dq.prod ∧ R * R = (k : ℤ) - lam ∧ R % 2 = 0 ∧
    Nat.Coprime dp.prod R.natAbs ∧
    (∀ p ∈ List.range (R.natAbs + 1), R.natAbs % p = 0 → IsPrimeTD p →
      ∃ i ∈ List.range (dp.prod + 1), 0 < i ∧ ∀ d ∈ dp, (p ^ i + 1) % d = 0) ∧
    1 ≤ t ∧ Nat.Coprime (t - 1) dp.prod ∧
    (∃ i ∈ List.range (dq.prod + 1), 0 < i ∧ ∀ d ∈ dq, (2 ^ i + 1) % d = 0) ∧
    (∀ d ∈ dp, M % d = 1 % d) ∧ (∀ d ∈ dq, M % d = 0)

instance (ds dp dq : List ℕ) (k : ℕ) (lam : ℤ) (t : ℕ) (R : ℤ) (cP cQ M : ℕ) :
    Decidable (SpikeNum ds dp dq k lam t R cP cQ M) := by
  unfold SpikeNum; infer_instance

theorem neg_of_add_one_dvd {ds : List ℕ} {N : ℕ} (h : ∀ d ∈ ds, (N + 1) % d = 0) (y : Grp ds) :
    N • y = -y :=
  eq_neg_of_add_eq_zero_left (by
    rw [← succ_nsmul]
    exact Grp.nsmul_eq_zero ds (fun d hd => Nat.dvd_of_mod_eq_zero (h d hd)) y)

/-- `even_of_spike` on a row: every fibre of `quot ms ds` is even. -/
theorem even_of_spikeRow {ms ds dp dq as us : List ℕ} {k t cP cQ M : ℕ} {lam s R : ℤ}
    (hds : ∀ d ∈ ds, 0 < d) (hdp : ∀ d ∈ dp, 0 < d) (hdq : ∀ d ∈ dq, 0 < d)
    (hdv : Dvds ds ms) (hP : Dvds dp ds) (hQ : Dvds dq ds) (hF : FormOk 2 as ms)
    (hu : quot ms ds hdv (Grp.ofList ms us) = 0)
    (hεu : form 2 as ms hF (Grp.ofList ms us) = 1) (hrow : CosetRow ms ds 2 k lam t s)
    (hnum : SpikeNum ds dp dq k lam t R cP cQ M) (hspike : spikeOK dp.prod R s cP = true)
    (inst : Fintype (Grp ms)) {D : Grp ms → SignType} (hD : @IsSDS (Grp ms) _ inst k lam D) :
    ∀ x, (2 : ℤ) ∣ twist (form 2 as ms hF) (quot ms ds hdv) D x := by
  obtain ⟨-, hprod, hn0, hcop, htH, hpf, hss⟩ := hrow
  obtain ⟨hcP, hcQ, hpP, hcQp, hcQo, hQo, hQ1, hR, hR2, hcopP, hscP, ht1, htP1, hscQ, hMP,
    hMQ⟩ := hnum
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
  refine even_of_spike (M := M) hD (quot ms ds hdv) (quot_surjective ms ds hdv) hcard
    (form 2 as ms hF)
    hu hεu hn0.ne' (by rw [hnn, Grp.card_eq]; exact Nat.isCoprime_iff_coprime.2 hcop)
    (by rw [Grp.card_eq]; exact htH) (fun p hp hpn => ?_) (quot ds dp hP)
    (quot_surjective ds dp hP) (quot ds dq hQ) (quot_surjective ds dq hQ)
    (by rw [Grp.card_eq, Grp.card_eq]; exact hcP) (by rw [Grp.card_eq, Grp.card_eq]; exact hcQ)
    (by rw [Grp.card_eq]; exact hpP.prime) hcQp.prime (Nat.odd_iff.2 hcQo)
    (by rw [Grp.card_eq]; exact Nat.odd_iff.2 hQo) (Grp.exists_ne_zero dq hQ1) hR
    (Int.dvd_of_emod_eq_zero hR2) (fun p hp hpR => ?_) ?_ (fun y hy => ?_) ?_
    (fun y => ?_) (fun y => ?_) (by rw [hss, Grp.card_eq, hprod]; push_cast; ring)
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
  · -- `t y = y` forces `y = 0`: `t − 1` is prime to `|P|`
    have hinj : Function.Injective fun y : Grp dp => (t - 1) • y := by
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
  · exact (Grp.nsmul_eq_of_mod dp hMP y).trans (one_nsmul y)
  · exact Grp.nsmul_eq_zero dq (fun d hd => Nat.dvd_of_mod_eq_zero (hMQ d hd)) y

/-- A row closed by S5 and `2 |s| > k + λ`. -/
theorem not_hasSDS_of_spikeSumRow {ms ds dp dq as us : List ℕ} {k t cP cQ M : ℕ}
    {lam s R : ℤ} (hds : ∀ d ∈ ds, 0 < d) (hdp : ∀ d ∈ dp, 0 < d)
    (hdq : ∀ d ∈ dq, 0 < d) (hdv : Dvds ds ms) (hP : Dvds dp ds) (hQ : Dvds dq ds)
    (hF : FormOk 2 as ms) (hu : quot ms ds hdv (Grp.ofList ms us) = 0)
    (hεu : form 2 as ms hF (Grp.ofList ms us) = 1) (hrow : CosetRow ms ds 2 k lam t s)
    (hnum : SpikeNum ds dp dq k lam t R cP cQ M) (hspike : spikeOK dp.prod R s cP = true)
    (hlt : ((k : ℤ) + lam) ^ 2 < 4 * (s * s)) (inst : Fintype (Grp ms)) :
    ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  have hev := even_of_spikeRow hds hdp hdq hdv hP hQ hF hu hεu hrow hnum hspike inst hD
  obtain ⟨-, hprod, -, -, -, -, hss⟩ := hrow
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  have hcard : Fintype.card (Grp ms) = 2 * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  refine false_of_even_sum hD (quot ms ds hdv) (quot_surjective ms ds hdv) hcard
    (form 2 as ms hF) hu hεu hev ?_
  rw [hss, hprod] at hlt
  rw [Grp.card_eq]
  push_cast at hlt ⊢
  linarith

/-- A row closed by S5 and no `T` with `T T* = n/4 = p^e` (`Halving.halfCheck`). -/
theorem not_hasSDS_of_spikeNoTRow {ms ds dp dq as us : List ℕ} {k t cP cQ M p e : ℕ}
    {lam s R m s₂ : ℤ} (hds : ∀ d ∈ ds, 0 < d) (hdp : ∀ d ∈ dp, 0 < d)
    (hdq : ∀ d ∈ dq, 0 < d) (hdv : Dvds ds ms) (hP : Dvds dp ds) (hQ : Dvds dq ds)
    (hF : FormOk 2 as ms) (hu : quot ms ds hdv (Grp.ofList ms us) = 0)
    (hεu : form 2 as ms hF (Grp.ofList ms us) = 1) (hrow : CosetRow ms ds 2 k lam t s)
    (hnum : SpikeNum ds dp dq k lam t R cP cQ M) (hspike : spikeOK dp.prod R s cP = true)
    (hm : 4 * m = (k : ℤ) - lam) (hp : IsPrimeTD p) (hpV : Nat.Coprime p ds.prod)
    (hpe : m = (p : ℤ) ^ e) (hs₂ : s₂ * s₂ = m)
    (hT : onGrp ds (fun v add => Halving.halfCheck v add 1 m 0 m p s₂) = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hds', hT⟩ := onGrp_spec hT
  have hev := even_of_spikeRow hds hdp hdq hdv hP hQ hF hu hεu hrow hnum hspike inst hD
  obtain ⟨-, hprod, -, -, -, -, -⟩ := hrow
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  let _ : Indexed (Grp ds) := Grp.indexed ds hds'
  have hcard : Fintype.card (Grp ms) = 2 * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  exact false_of_even_noT hD (quot ms ds hdv) (quot_surjective ms ds hdv) hcard
    (form 2 as ms hF) hu hεu hev hm hp.prime (by rw [Grp.card_eq]; exact hpV) hpe hs₂ hT

/-- A row closed by S5 and a `none` row for `X / 2` on `V`. -/
theorem not_hasSDS_of_spikeHalfRow {ms ds dp dq as us : List ℕ} {k t cP cQ M kZ : ℕ}
    {lam s R lamZ : ℤ} (hds : ∀ d ∈ ds, 0 < d) (hdp : ∀ d ∈ dp, 0 < d)
    (hdq : ∀ d ∈ dq, 0 < d) (hdv : Dvds ds ms) (hP : Dvds dp ds) (hQ : Dvds dq ds)
    (hF : FormOk 2 as ms) (hu : quot ms ds hdv (Grp.ofList ms us) = 0)
    (hεu : form 2 as ms hF (Grp.ofList ms us) = 1) (hrow : CosetRow ms ds 2 k lam t s)
    (hnum : SpikeNum ds dp dq k lam t R cP cQ M) (hspike : spikeOK dp.prod R s cP = true)
    (hk : 4 * (kZ : ℤ) = k + lam) (hl : 2 * lamZ = lam)
    (hZ : ∀ inst : Fintype (Grp ds), ¬ @HasSDS (Grp ds) _ inst kZ lamZ)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  have hev := even_of_spikeRow hds hdp hdq hdv hP hQ hF hu hεu hrow hnum hspike inst hD
  obtain ⟨-, hprod, -, -, -, -, -⟩ := hrow
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  have hcard : Fintype.card (Grp ms) = 2 * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  exact hZ _ (hasSDS_of_even hD (quot ms ds hdv) (quot_surjective ms ds hdv) hcard
    (form 2 as ms hF) hu hεu hev hk hl)

end SpikeRule

end SignedDifferenceSets
