module

public import SignedDifferenceSets.ChannelJoin
public import SignedDifferenceSets.HalvedJoin
public import SignedDifferenceSets.MaDescentFull
public import SignedDifferenceSets.DividedDescent
public import SignedDifferenceSets.Rigid

/-!
# The spike rule on `Z₂ × V` (H0 ideator's S1–S5, review R94)

`ψ : G →+ V` with fibres `{x, x + u}`, `ε u = 1`, `X = contract ψ D`, `W = twist ε ψ D`
(`X ≡ W mod 2`). Let `πP : V →+ P`, `πQ : V →+ Q` split `V = P × Q`, `|P| = p` prime, every
prime of `R = √n` self-conjugate on `P`, `2` self-conjugate on `Q`.
- S1: on `P` both images are rigid (C54): `X^P = β + e R [h]`, `W^P = β' + e' R [g]`.
- S2: C9/C10 fix `X(· + b_X)`, `W(· + b_W)` by `t`; on `P` this pins `h = πP b_X`,
  `g = πP b_W` (`t − 1` injective on `P`), and the parity of `W` is periodic along
  `d = (1 − t)(b_X − b_W)`.
- If `h ≠ g`, `πP d ≠ 0` generates `P`, so the parity of `W` is constant on every coset of
  `ker πQ`; `W^Q` is even (C5 with `2`), so with `|P|` odd every fibre is even.
- If `h = g`, S3: `|X^P ± W^P| ≤ 2|Q|` at the spike, which `spikeOK` rules out.
So every fibre is even (`even_of_spike`). The even branch: `false_of_even_sum` (`2|s| > k + λ`),
`false_of_even_noT` (`T = W/2` has `T T* = n/4`; a coset search), `hasSDS_of_even` (`X/2` is an
SDS on `V`).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace SpikeRule

open KleinTomography

/-! ### The spike test -/

/-- S3/S5's test: for no signs `σ, e, σ', e'` with exact `β = (σ s − e R)/p`,
`β' = (σ' R − e' R)/p` do both halves fit: `|β + β' + (e + e') R| ≤ 2c` and
`|β − β' + (e − e') R| ≤ 2c`. -/
def spikeOK (p : ℕ) (R s : ℤ) (c : ℕ) : Bool :=
  [1, -1].all fun σ : ℤ => [1, -1].all fun e : ℤ => [1, -1].all fun σ' : ℤ =>
    [1, -1].all fun e' : ℤ =>
      !(decide ((p : ℤ) ∣ σ * s - e * R) && decide ((p : ℤ) ∣ σ' * R - e' * R) &&
        decide (|(σ * s - e * R) / p + (σ' * R - e' * R) / p + (e + e') * R| ≤ 2 * c) &&
        decide (|(σ * s - e * R) / p - (σ' * R - e' * R) / p + (e - e') * R| ≤ 2 * c))

theorem mem_signs {σ : ℤ} (h : σ = 1 ∨ σ = -1) : σ ∈ ([1, -1] : List ℤ) := by
  rcases h with rfl | rfl <;> simp

theorem false_of_spikeOK {p c : ℕ} {R s : ℤ} (h : spikeOK p R s c = true) (hp : (p : ℤ) ≠ 0)
    {σ e σ' e' β β' : ℤ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) (he' : e' = 1 ∨ e' = -1) (hβ : p * β + e * R = σ * s)
    (hβ' : p * β' + e' * R = σ' * R) (h1 : |β + β' + (e + e') * R| ≤ 2 * c)
    (h2 : |β - β' + (e - e') * R| ≤ 2 * c) : False := by
  have k := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
    (List.all_eq_true.1 h σ (mem_signs hσ)) e (mem_signs he)) σ' (mem_signs hσ')) e'
    (mem_signs he')
  have hb : (σ * s - e * R) / p = β := by
    rw [← hβ, add_sub_cancel_right, Int.mul_ediv_cancel_left _ hp]
  have hb' : (σ' * R - e' * R) / p = β' := by
    rw [← hβ', add_sub_cancel_right, Int.mul_ediv_cancel_left _ hp]
  have d1 : (p : ℤ) ∣ σ * s - e * R := ⟨β, by rw [← hβ]; ring⟩
  have d2 : (p : ℤ) ∣ σ' * R - e' * R := ⟨β', by rw [← hβ']; ring⟩
  simp [hb, hb', d1, d2, h1, h2] at k

/-- A constant plus a spike sums to `|P| β + e`. -/
theorem sum_spike {P : Type*} [Fintype P] [DecidableEq P] {F : P → ℤ} {β e : ℤ} {h : P}
    (hF : ∀ y, F y = β + if y = h then e else 0) : ∑ y, F y = Fintype.card P * β + e := by
  simp only [hF, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ,
    ite_true]

/-! ### Fixed translates on a quotient -/

section Fixed

variable {V P : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup P] [DecidableEq P]

/-- The fibre sums of a `t`-fixed translate `a (· + b)` along `π` are fixed at `π b`. -/
theorem fibre_fixed {a : V → ℤ} {t : ℕ} (htV : Function.Bijective fun x : V => t • x)
    (π : V →+ P) (htP : Function.Injective fun y : P => t • y) {b : V}
    (hfix : ∀ x, a (t • x + b) = a (x + b)) (y : P) :
    ∑ x ∈ univ.filter (fun x => π x = t • y + π b), a x =
      ∑ x ∈ univ.filter (fun x => π x = y + π b), a x := by
  rw [sum_filter, sum_filter]
  have hbij : Function.Bijective fun x : V => t • x + b := (Equiv.addRight b).bijective.comp htV
  have e1 : ∑ x, (if π x = t • y + π b then a x else 0) =
      ∑ x, (if π x = y then a (t • x + b) else 0) := by
    refine (Fintype.sum_bijective _ hbij _ _ fun x => ?_).symm
    simp only [map_add, map_nsmul]
    by_cases hx : π x = y
    · rw [ite_eq_left hx, ite_eq_left (by rw [hx])]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx (htP (add_right_cancel h))]
  have e2 : ∑ x, (if π x = y + π b then a x else 0) =
      ∑ x, (if π x = y then a (x + b) else 0) := by
    refine (Fintype.sum_bijective _ (Equiv.addRight b).bijective _ _ fun x => ?_).symm
    simp only [Equiv.coe_addRight, map_add]
    by_cases hx : π x = y
    · rw [ite_eq_left hx, ite_eq_left (by rw [hx])]
    · rw [ite_eq_right hx, ite_eq_right fun h => hx (add_right_cancel h)]
  rw [e1, e2]
  exact sum_congr rfl fun x _ => by rw [hfix]

/-- A spike fixed by `t` (with `t − 1` injective) sits at the centre. -/
theorem spike_eq_of_fixed {F : P → ℤ} {β e : ℤ} {h c : P} {t : ℕ} (he : e ≠ 0)
    (hF : ∀ y, F y = β + if y = h then e else 0) (hfix : ∀ y, F (t • y + c) = F (y + c))
    (htP : ∀ y : P, t • y = y → y = 0) : h = c := by
  have h1 := hfix (h - c)
  rw [hF, hF, sub_add_cancel, ite_eq_left rfl] at h1
  by_cases hy : t • (h - c) + c = h
  · exact sub_eq_zero.1 (htP _ (eq_sub_of_add_eq hy))
  · rw [ite_eq_right hy] at h1
    exact absurd (by linarith : e = 0) he

end Fixed

/-! ### Columns of a fibre of size 2 -/

section Col

variable {G V : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]
  [DecidableEq V]

/-- `X ≡ W (mod 2)`, `|X ± W| ≤ 2` on every fibre `{x, x + u}`. -/
theorem col_facts (ψ : G →+ V) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card V) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0)
    (hεu : ε u = 1) (D : G → SignType) (x : V) :
    ((contract ψ D x : ℤ) : ZMod 2) = ((twist ε ψ D x : ℤ) : ZMod 2) ∧
      |contract ψ D x + twist ε ψ D x| ≤ 2 ∧ |contract ψ D x - twist ε ψ D x| ≤ 2 := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := (colOK_iff _ _).1 (col_twoFibre ψ hψ hcard ε hu hεu D x).1
  refine ⟨?_, abs_le.2 ⟨h1, h2⟩, abs_le.2 ⟨h3, h4⟩⟩
  have h0 : ((contract ψ D x + twist ε ψ D x : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (Int.dvd_of_emod_eq_zero h5)
  push_cast at h0
  rw [← ZMod.neg_eq_self_mod_two ((twist ε ψ D x : ℤ) : ZMod 2)]
  exact eq_neg_of_add_eq_zero_left h0

end Col

/-! ### S1–S5: every fibre is even -/

section Main

variable {G V P Q : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [Fintype V]
  [DecidableEq V] [AddCommGroup P] [Fintype P] [AddCommGroup Q] [Fintype Q] {k : ℕ} {lam : ℤ}
  {D : G → SignType}

/-- S1–S5: under the spike test every fibre of `ψ` is even (`W ≡ 0 mod 2`). -/
theorem even_of_spike (hD : IsSDS k lam D) (ψ : G →+ V) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card V) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0)
    (hεu : ε u = 1) (hn0 : (k : ℤ) - lam ≠ 0)
    (hcop : IsCoprime (Fintype.card V : ℤ) ((k : ℤ) - lam)) {t : ℕ}
    (htV : Nat.Coprime t (Fintype.card V))
    (ht : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam → ∃ f : ℕ, ∀ x : V, t • x = p ^ f • x)
    (πP : V →+ P) (hπP : Function.Surjective πP) (πQ : V →+ Q) (hπQ : Function.Surjective πQ)
    {cP cQ : ℕ}
    (hcP : Fintype.card V = cP * Fintype.card P) (hcQ : Fintype.card V = cQ * Fintype.card Q)
    (hpP : (Fintype.card P).Prime) (hcQp : cQ.Prime) (hcQo : Odd cQ) (hQo : Odd (Fintype.card Q))
    (hQ1 : ∃ y : Q, y ≠ 0) {R : ℤ} (hR : R * R = (k : ℤ) - lam) (hR2 : (2 : ℤ) ∣ R)
    (hscP : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ R → ∃ i : ℕ, 0 < i ∧ ∀ y : P, p ^ i • y = -y)
    (hcopP : IsCoprime (Fintype.card P : ℤ) R) (htP : ∀ y : P, t • y = y → y = 0)
    (hscQ : ∃ i : ℕ, 0 < i ∧ ∀ y : Q, 2 ^ i • y = -y) {M : ℕ} (hMP : ∀ y : P, M • y = y)
    (hMQ : ∀ y : Q, M • y = 0) {s : ℤ} (hs : s * s = k + lam * (2 * Fintype.card V - 1))
    (hspike : spikeOK (Fintype.card P) R s cP = true) :
    ∀ x, (2 : ℤ) ∣ twist ε ψ D x := by
  classical
  let _ : DecidableEq P := Classical.decEq P
  let _ : DecidableEq Q := Classical.decEq Q
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact hn0 (by rw [← hR]; ring)
  -- the centres (C9/C10)
  obtain ⟨bX, hbX⟩ := hD.exists_translate_fixed_contract' ψ hψ hcard hn0 hcop
  obtain ⟨bW, hbW⟩ := hD.exists_translate_fixed_twist ε ψ hu hεu hn0 hcop
  have hX := hbX t htV ht
  have hW := hbW t htV ht
  have htVi : Function.Injective fun x : V => t • x := by
    simpa only [natCast_zsmul] using
      zsmul_injective_of_isCoprime (G := V) (z := t) (Nat.isCoprime_iff_coprime.2 htV)
  have htVb : Function.Bijective fun x : V => t • x := Finite.injective_iff_bijective.1 htVi
  have htPc : Nat.Coprime t (Fintype.card P) :=
    Nat.Coprime.coprime_dvd_right ⟨cP, by rw [hcP, mul_comm]⟩ htV
  have htPi : Function.Injective fun y : P => t • y := by
    simpa only [natCast_zsmul] using
      zsmul_injective_of_isCoprime (G := P) (z := t) (Nat.isCoprime_iff_coprime.2 htPc)
  have hcol := col_facts ψ hψ hcard ε hu hεu D
  -- S1 on `P`
  set φP : G →+ P := πP.comp ψ with hφPdef
  have hφP : Function.Surjective φP := hπP.comp hψ
  have hcardP : Fintype.card G = (2 * cP) * Fintype.card P := by rw [hcard, hcP]; ring
  have huP : φP u = 0 := by simp [φP, hu]
  have hP2 : 2 ≤ Fintype.card P := hpP.two_le
  have hP1 : ∃ y : P, y ≠ 0 := by
    obtain ⟨y, z, hyz⟩ := Fintype.exists_pair_of_one_lt_card hpP.one_lt
    by_cases hy : y = 0
    · exact ⟨z, fun hz => hyz (hy.trans hz.symm)⟩
    · exact ⟨y, hy⟩
  have hXa : ∀ g, ∑ h, contract φP D h * contract φP D (h + g) =
      (if g = 0 then R * R else 0) + lam * ((2 * cP : ℕ) : ℤ) := by
    intro g
    rw [hR]
    exact DividedDescent.IsSDS.contract_autocorr_ite hD φP hφP hcardP g
  have hWa : ∀ g, ∑ h, twist ε φP D h * twist ε φP D (h + g) =
      (if g = 0 then R * R else 0) + 0 := by
    intro g
    rw [add_zero, hR]
    exact twist_autocorr_of_isSDS hD ε φP huP hεu g
  obtain ⟨β, h, eX, heX, hFX⟩ :=
    Rigid.eq_rigid hR0 hXa (Rigid.congr_mod_of_selfConj hR0 hXa hscP hcopP hP1) hP2
  obtain ⟨β', g, eW, heW, hFW⟩ :=
    Rigid.eq_rigid hR0 hWa (Rigid.congr_mod_of_selfConj hR0 hWa hscP hcopP hP1) hP2
  have heX0 : eX * R ≠ 0 := mul_ne_zero (by rcases heX with rfl | rfl <;> decide) hR0
  have heW0 : eW * R ≠ 0 := mul_ne_zero (by rcases heW with rfl | rfl <;> decide) hR0
  -- S2: the spikes sit at the centres
  have hXP : ∀ y, contract φP D (t • y + πP bX) = contract φP D (y + πP bX) := fun y => by
    rw [hφPdef, contract_comp, contract_comp]
    exact fibre_fixed htVb πP htPi hX y
  have hWP : ∀ y, twist ε φP D (t • y + πP bW) = twist ε φP D (y + πP bW) := fun y => by
    rw [hφPdef, HalvedJoin.twist_comp, HalvedJoin.twist_comp]
    exact fibre_fixed htVb πP htPi hW y
  have hh : h = πP bX := spike_eq_of_fixed heX0 hFX hXP htP
  have hg : g = πP bW := spike_eq_of_fixed heW0 hFW hWP htP
  by_cases hhg : πP bX = πP bW
  · -- S3: both halves at the spike
    exfalso
    have hfib : (univ.filter fun x => πP x = h).card = cP := card_fibre_eq hπP hcP h
    have hsum : ∀ (F : V → ℤ), (∀ x, |F x| ≤ 2) →
        |∑ x ∈ univ.filter (fun x => πP x = h), F x| ≤ 2 * cP := by
      intro F hF
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hF x).trans ?_)
      rw [sum_const, hfib, nsmul_eq_mul]
      linarith
    have hb1 := hsum (fun x => contract ψ D x + twist ε ψ D x) fun x => (hcol x).2.1
    have hb2 := hsum (fun x => contract ψ D x - twist ε ψ D x) fun x => (hcol x).2.2
    rw [sum_add_distrib, ← contract_comp, ← HalvedJoin.twist_comp, ← hφPdef] at hb1
    rw [sum_sub_distrib, ← contract_comp, ← HalvedJoin.twist_comp, ← hφPdef] at hb2
    have hgh : g = h := by rw [hg, hh, hhg]
    rw [hFX, hFW, ite_eq_left rfl, ite_eq_left hgh.symm] at hb1 hb2
    -- the sums
    have hsX : (∑ y, contract φP D y) * (∑ y, contract φP D y) = s * s := by
      rw [← sq, hD.sum_contract_sq φP hφP hcardP, hs, hcP]
      push_cast
      ring
    have hsW : (∑ y, twist ε φP D y) * (∑ y, twist ε φP D y) = R * R := by
      rw [twist_sum_sq_of_isSDS hD ε φP huP hεu, hR]
    obtain ⟨σ, hσ, hσs⟩ := sign_of_mul_self hsX
    obtain ⟨σ', hσ', hσr⟩ := sign_of_mul_self hsW
    rw [sum_spike hFX] at hσs
    rw [sum_spike hFW] at hσr
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ2' : σ' * σ' = 1 := by rcases hσ' with rfl | rfl <;> norm_num
    refine false_of_spikeOK hspike (by exact_mod_cast hpP.ne_zero) hσ heX hσ' heW
      (β := β) (β' := β') ?_ ?_ ?_ ?_
    · linear_combination σ * hσs - (Fintype.card P * β + eX * R) * hσ2
    · linear_combination σ' * hσr - (Fintype.card P * β' + eW * R) * hσ2'
    · convert hb1 using 2; ring
    · convert hb2 using 2; ring
  · -- the period: the parity of `W` is periodic along `d`
    set f : V → ZMod 2 := fun z => ((twist ε ψ D z : ℤ) : ZMod 2) with hf
    set d : V := (bX - bW) - t • (bX - bW) with hd
    have hper : ∀ y, f (y + d) = f y := by
      intro y
      obtain ⟨m, hm⟩ := htVb.2 (y - bW)
      change t • m = y - bW at hm
      have e1 : f y = f (m + bW) := by
        have := hW m
        rw [hm, sub_add_cancel] at this
        simp only [hf, this]
      have e2 : y + d = t • (m + bW - bX) + bX := by
        simp only [hd, smul_sub, smul_add]
        rw [hm]
        abel
      have e3 : f (t • (m + bW - bX) + bX) = f (m + bW) := by
        have := hX (m + bW - bX)
        rw [sub_add_cancel] at this
        simp only [hf]
        rw [← (hcol _).1, this, (hcol _).1]
      rw [e1, e2, e3]
    have hperZ : ∀ (j : ℤ) y, f (y + j • d) = f y := by
      intro j
      induction j using Int.induction_on with
      | zero => intro y; rw [zero_smul, add_zero]
      | succ j ih => intro y; rw [add_smul, one_smul, ← add_assoc, hper, ih]
      | pred j ih =>
        intro y
        rw [← ih y, show y + (-(j : ℤ)) • d = (y + (-(j : ℤ) - 1) • d) + d by
          rw [sub_smul, one_smul]; abel, hper]
    -- `e = M d` generates `ker πQ` (prime order `cQ`)
    have : Fact (Nat.card πQ.ker).Prime := ⟨by
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => AddMonoidHom.mem_ker (f := πQ)),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [show (univ.filter fun x => πQ x = 0) = fibre πQ 0 from rfl, card_fibre_eq hπQ hcQ 0]
      exact hcQp⟩
    have heK : (M : ℤ) • d ∈ πQ.ker := by
      rw [AddMonoidHom.mem_ker, map_zsmul, natCast_zsmul, hMQ]
    have hη : πP ((M : ℤ) • d) ≠ 0 := by
      rw [map_zsmul, natCast_zsmul, hMP]
      intro h0
      rw [hd, map_sub, map_nsmul, sub_eq_zero] at h0
      have h1 := htP _ h0.symm
      rw [map_sub, sub_eq_zero] at h1
      exact hhg h1
    have htop := (AddSubgroup.eq_bot_or_eq_top_of_prime_card
      (AddSubgroup.zmultiples (⟨(M : ℤ) • d, heK⟩ : πQ.ker))).resolve_left fun h0 => by
        have h1 := AddSubgroup.mem_bot.1 (h0 ▸ AddSubgroup.mem_zmultiples _)
        exact hη (by rw [show (M : ℤ) • d = 0 from congrArg Subtype.val h1, map_zero])
    have hker : ∀ z, πQ z = 0 → ∀ y, f (y + z) = f y := by
      intro z hz y
      obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
        (show (⟨z, hz⟩ : πQ.ker) ∈ AddSubgroup.zmultiples _ by
          rw [htop]; exact AddSubgroup.mem_top _)
      have hz' : z = (j * M) • d := by
        rw [mul_smul]
        exact (congrArg Subtype.val hj).symm
      rw [hz', hperZ]
    -- `W^Q` is even (C5 with `2`)
    set φQ : G →+ Q := πQ.comp ψ with hφQdef
    have huQ : φQ u = 0 := by simp [φQ, hu]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨i, hi, hci⟩ := hscQ
    have hQ2 : (Fintype.card Q : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 hQo
    have hWQa : ∀ g, ∑ h, twist ε φQ D h * twist ε φQ D (h + g) =
        (if g = 0 then (k : ℤ) - lam else 0) + 0 := fun g => by
      rw [add_zero]; exact twist_autocorr_of_isSDS hD ε φQ huQ hεu g
    have h4 : (2 : ℤ) ^ (2 * 1) ∣ (k : ℤ) - lam := by
      obtain ⟨r, hr⟩ := hR2
      exact ⟨r * r, by rw [← hR, hr]; ring⟩
    have hWQc := congr_pow_of_autocorr hi hci (by rw [hQ2]; exact one_ne_zero) hQ1 1 _ _ _ hWQa h4
    have hWQ0 : ∀ y, ((twist ε φQ D y : ℤ) : ZMod 2) = 0 := by
      have hsW : (∑ y, twist ε φQ D y) * (∑ y, twist ε φQ D y) = R * R := by
        rw [twist_sum_sq_of_isSDS hD ε φQ huQ hεu, hR]
      have hev : ((∑ y, twist ε φQ D y : ℤ) : ZMod 2) = 0 := by
        obtain ⟨σ, hσ, hσr⟩ := sign_of_mul_self hsW
        obtain ⟨r, hr⟩ := hR2
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨σ * r, ?_⟩
        rcases hσ with rfl | rfl <;> push_cast <;> linarith
      have hc : ∀ y, ((twist ε φQ D y : ℤ) : ZMod 2) = ((twist ε φQ D 0 : ℤ) : ZMod 2) :=
        fun y => (ZMod.intCast_eq_intCast_iff _ _ 2).2 (by simpa using hWQc y 0)
      have h0 : ((twist ε φQ D 0 : ℤ) : ZMod 2) = 0 := by
        rw [Int.cast_sum, sum_congr rfl fun y _ => hc y, sum_const, card_univ, nsmul_eq_mul,
          hQ2, one_mul] at hev
        exact hev
      intro y
      rw [hc y, h0]
    -- every fibre is even
    intro x₀
    have hfib : (univ.filter fun x => πQ x = πQ x₀).card = cQ := card_fibre_eq hπQ hcQ (πQ x₀)
    have h1 := hWQ0 (πQ x₀)
    rw [hφQdef, HalvedJoin.twist_comp, Int.cast_sum,
      sum_congr rfl fun x hx => (show f x = f x₀ by
        have hx' : πQ (x - x₀) = 0 := by
          rw [map_sub, (mem_filter.1 hx).2, sub_self]
        rw [← hker _ hx' x₀, add_sub_cancel]),
      sum_const, hfib, nsmul_eq_mul, (ZMod.natCast_eq_one_iff_odd).2 hcQo, one_mul] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h1

end Main

end SpikeRule

end SignedDifferenceSets
