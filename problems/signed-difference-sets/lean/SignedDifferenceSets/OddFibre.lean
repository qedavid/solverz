module

public import SignedDifferenceSets.QuotLift
public import SignedDifferenceSets.LiftSearch

/-!
# The odd-fibre split on `Z₂ × V` (R93), closed by lifted lists

`ψ : G →+ V` with fibres `{x, x + u}`, `ε u = 1`, `|V|` prime to `n = k − λ`. The contraction
`P = contract ψ D` and the channel `X = twist ε ψ D` (`X X⁽⁻¹⁾ = n`) each have a translate fixed by
every multiplier `t` of `V` (C10, C53), so up to sign each lies in a complete list
(`ListComplete`; built by `QuotLift.mem_of_lift` from short lists on two quotients of `V`).
`P ≡ X (mod 2)`: the odd-fibre set `S` is where `X` is odd.
- No channel at all (`Lx = []`): no SDS (`false_of_noTwist`).
- The join of the two branches (R93 F1): an entry of each list and a relative shift must meet
  every column `(P ± X)/2 ∈ {0, ±1}` and the count `k` (`ChannelJoin.join1`); when none does, no SDS
  (`false_of_liftJoin`).
Rows `not_hasSDS_of_noTwistRow`, `not_hasSDS_of_liftJoinRow`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace OddFibre

open CosetSearch OrbitSearch KleinTomography QuotLift

/-- `L` holds every `t`-fixed `a` on `H` with `VecDemands C Q T K` and `Σ a = s`, as shifted class
values. -/
def ListComplete (H : Type*) [AddCommGroup H] [Fintype H] [Indexed H] (C : ℕ) (Q T K : ℤ)
    (t : ℕ) (s : ℤ) (L : List (List ℕ)) : Prop :=
  ∀ a : H → ℤ, VecDemands C Q T K a → (∀ x, a (t • x) = a x) → ∑ x, a x = s →
    (sortedCls (Indexed.size H) (Indexed.addIdx H) t).map
      (fun cz => shiftVal C (natFun a cz.1)) ∈ L

section Entry

variable {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H]

omit [Indexed H] in
theorem VecDemands.sign {c : ℕ} {Q T K : ℤ} {b : H → ℤ} (hb : VecDemands c Q T K b) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : VecDemands c Q T K (fun h => σ * b h) := by
  rcases hσ with rfl | rfl
  · simpa only [one_mul] using hb
  · simpa only [neg_one_mul] using hb.neg

/-- A `t`-fixed translate of `b`, signed so that its sum is `s`, lies in a complete list and is
read back by `entryVal`. -/
theorem exists_liftEntry {C : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ} {L : List (List ℕ)}
    (hL : ListComplete H C Q T K t s L) (hl : cycLabelsOK (Indexed.size H) (Indexed.addIdx H) t)
    {b : H → ℤ} {b₀ : H} (hd : VecDemands C Q T K b) (hfix : ∀ x, b (t • x + b₀) = b (x + b₀))
    (hs : (∑ x, b x) * (∑ x, b x) = s * s) :
    ∃ us ∈ L, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ x : H,
      entryVal (Indexed.size H) (Indexed.addIdx H) t C us (Indexed.equiv x) = σ * b (x + b₀) := by
  obtain ⟨σ, hσ, hσs⟩ := sign_of_mul_self hs
  let b' : H → ℤ := fun x => σ * b (x + b₀)
  have hd' : VecDemands C Q T K b' := VecDemands.sign (hd.translate b₀) hσ
  have ht' : ∀ x, b' (t • x) = b' x := fun x => by simp only [b', hfix]
  have hs' : ∑ x, b' x = s := by
    simp only [b']
    rw [← Finset.mul_sum, Fintype.sum_equiv (Equiv.addRight b₀) (fun x => b (x + b₀)) b
      fun _ => rfl, hσs]
  refine ⟨_, hL b' hd' ht' hs', σ, hσ, fun x => ?_⟩
  obtain ⟨hinv, hb⟩ := natFun_facts ht' hd'.bound
  rw [entryVal_eq hl hinv hb (Indexed.equiv x).isLt, natFun_equiv]

end Entry

section Branches

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H] [Indexed H] {k : ℕ} {lam : ℤ} {D : G → SignType}

omit [Indexed H] in
/-- The channel of order 2 meets `VecDemands 2 n 0 n`. -/
theorem twist_vecDemands (hD : IsSDS k lam D) (ε : G →+ ZMod 2) (ψ : G →+ H)
    (hψ : Function.Surjective ψ) (hcard : Fintype.card G = 2 * Fintype.card H) {u : G}
    (hu : ψ u = 0) (hεu : ε u = 1) {n : ℕ} (hn : (n : ℤ) = k - lam) :
    VecDemands 2 n 0 n (twist ε ψ D) := by
  have h := twist_demands hD ε ψ hψ hcard hu hεu hn
  exact ⟨h.bound, by rw [h.sq]; ring, fun g hg => by rw [h.corr g hg]; ring, h.abs, h.parity⟩

omit [Indexed H] in
/-- The contraction meets `VecDemands 2 (k + λ) (2λ) k`. -/
theorem contract_vecDemands (hD : IsSDS k lam D) (ψ : G →+ H) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card H) :
    VecDemands 2 (k + lam) (2 * lam) k (contract ψ D) := by
  have hfib := card_fibre_eq hψ hcard
  refine ⟨fun h => ?_, ?_, fun g hg => ?_, hD.sum_abs_contract_le ψ,
    hD.sum_abs_contract_parity ψ⟩
  · have := abs_contract_le ψ D h
    rw [hfib] at this
    exact_mod_cast this
  · rw [hD.contract_sq ψ, hfib 0]
    push_cast
    ring
  · rw [hD.contract_autocorr ψ g hg, hfib]
    push_cast
    ring

omit [DecidableEq H] in
/-- No SDS when the complete list of `t`-fixed channels of order 2 (sum `r = √n`) is empty. -/
theorem false_of_noTwist (hD : IsSDS k lam D) (ψ : G →+ H) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card H) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0)
    (hεu : ε u = 1) {n : ℕ} (hn : (n : ℤ) = k - lam) (hn0 : 0 < n)
    (hcop : Nat.Coprime (Fintype.card H) n) {t : ℕ} (htH : Nat.Coprime t (Fintype.card H))
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x) {r : ℤ}
    (hr : r * r = n) (hl : cycLabelsOK (Indexed.size H) (Indexed.addIdx H) t = true)
    (hL : ListComplete H 2 n 0 n t r []) : False := by
  classical
  have hn0' : (k : ℤ) - lam ≠ 0 := by rw [← hn]; exact_mod_cast hn0.ne'
  have hcop' : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam) := by
    rw [← hn]; exact Nat.isCoprime_iff_coprime.2 hcop
  have ht' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x :=
    fun p hp hpn => ht p hp (by rw [← hn] at hpn; exact_mod_cast hpn)
  obtain ⟨b₁, hb₁⟩ := hD.exists_translate_fixed_twist ε ψ hu hεu hn0' hcop'
  have hsx : (∑ h, twist ε ψ D h) * (∑ h, twist ε ψ D h) = r * r := by
    rw [twist_sum_sq_of_isSDS hD ε ψ hu hεu, hr, hn]
  obtain ⟨us, hus, -⟩ := exists_liftEntry hL hl
    (twist_vecDemands hD ε ψ hψ hcard hu hεu hn) (hb₁ t htH ht') hsx
  simp at hus

omit [DecidableEq H] in
/-- The join of the branches with complete lists: no SDS when no contraction entry, channel
entry and relative shift meet every column and the count `k` (`join1`). -/
theorem false_of_liftJoin (hD : IsSDS k lam D) (ψ : G →+ H) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = 2 * Fintype.card H) (ε : G →+ ZMod 2) {u : G} (hu : ψ u = 0)
    (hεu : ε u = 1) {n : ℕ} (hn : (n : ℤ) = k - lam) (hn0 : 0 < n)
    (hcop : Nat.Coprime (Fintype.card H) n) {t : ℕ} (htH : Nat.Coprime t (Fintype.card H))
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x) {s r : ℤ}
    (hs : s * s = k + lam * (2 * Fintype.card H - 1)) (hr : r * r = n)
    (hl : cycLabelsOK (Indexed.size H) (Indexed.addIdx H) t = true) {Lc Lx : List (List ℕ)}
    (hLc : ListComplete H 2 (k + lam) (2 * lam) k t s Lc) (hLx : ListComplete H 2 n 0 n t r Lx)
    (hj : join1 (Indexed.size H) (Indexed.addIdx H) t 2 k Lc Lx = true) : False := by
  classical
  have hn0' : (k : ℤ) - lam ≠ 0 := by rw [← hn]; exact_mod_cast hn0.ne'
  have hcop' : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam) := by
    rw [← hn]; exact Nat.isCoprime_iff_coprime.2 hcop
  have ht' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x :=
    fun p hp hpn => ht p hp (by rw [← hn] at hpn; exact_mod_cast hpn)
  -- the contraction
  obtain ⟨b₀, hb₀⟩ := hD.exists_translate_fixed_contract' ψ hψ hcard hn0' hcop'
  have hsa : (∑ h, contract ψ D h) * (∑ h, contract ψ D h) = s * s := by
    rw [← sq, hD.sum_contract_sq ψ hψ hcard, hs]
    push_cast
    ring
  obtain ⟨uc, huc, σ, hσ, hcv⟩ := exists_liftEntry hLc hl (contract_vecDemands hD ψ hψ hcard)
    (hb₀ t htH ht') hsa
  -- the channel
  obtain ⟨b₁, hb₁⟩ := hD.exists_translate_fixed_twist ε ψ hu hεu hn0' hcop'
  have hsx : (∑ h, twist ε ψ D h) * (∑ h, twist ε ψ D h) = r * r := by
    rw [twist_sum_sq_of_isSDS hD ε ψ hu hεu, hr, hn]
  obtain ⟨ux, hux, τ, hτ, hxv⟩ := exists_liftEntry hLx hl
    (twist_vecDemands hD ε ψ hψ hcard hu hεu hn) (hb₁ t htH ht') hsx
  -- the pair `(uc, ux)` with `γ = b₀ − b₁` passes, against `join1`
  simp only [join1, List.all_eq_true] at hj
  have hγ := (allTo_iff _ _).1 (hj uc huc ux hux) _ (Indexed.equiv (b₀ - b₁)).isLt
  have hcol (x : H) :
      entryVal (Indexed.size H) (Indexed.addIdx H) t 2 ux
        (Indexed.addIdx H (Indexed.equiv x) (Indexed.equiv (b₀ - b₁))) =
          τ * twist ε ψ D (x + b₀) := by
    rw [← Indexed.equiv_add, hxv, show x + (b₀ - b₁) + b₁ = x + b₀ by abel]
  have hp : pairOK (Indexed.size H) (Indexed.addIdx H) k
      (entryVal (Indexed.size H) (Indexed.addIdx H) t 2 uc)
      (entryVal (Indexed.size H) (Indexed.addIdx H) t 2 ux) (Indexed.equiv (b₀ - b₁)) = true := by
    simp only [pairOK, Bool.and_eq_true, allTo_iff, beq_iff_eq]
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := exists_equiv_eq hy
      rw [hcv, hcol, colOK_signs hσ hτ]
      exact (col_twoFibre ψ hψ hcard ε hu hεu D (x + b₀)).1
    · rw [sumTo_eq, ← sum_equiv (G := H)]
      simp only [hcv, hcol, abs_signs hσ, abs_signs hτ]
      rw [Fintype.sum_equiv (Equiv.addRight b₀)
        (fun x => max |contract ψ D (x + b₀)| |twist ε ψ D (x + b₀)|)
        (fun x => max |contract ψ D x| |twist ε ψ D x|) fun _ => rfl,
        Finset.sum_congr rfl fun h _ => (col_twoFibre ψ hψ hcard ε hu hεu D h).2, sum_fibre,
        hD.sum_abs]
  rw [hp] at hγ
  exact absurd hγ (by decide)

end Branches

/-! ### Rows -/

open LiftSearch in
/-- `ListComplete` on `Grp ds` from the lists on two quotients `Grp q₁`, `Grp q₂` (fibres
`c₁ = |ds| / |q₁|`, `c₂`) and the lifted search over every pair of their vectors. -/
theorem listComplete_grp {ds q₁ q₂ : List ℕ} (hds : ∀ d ∈ ds, 0 < d) (h₁ : Dvds q₁ ds)
    (h₂ : Dvds q₂ ds) {c₁ c₂ C Q : ℕ} {T K : ℤ} {t : ℕ} {s : ℤ}
    {L L₁ L₂ : List (List ℕ)} {V₁ V₂ : List (List ℤ)} (hc₁ : ds.prod = c₁ * q₁.prod)
    (hc₂ : ds.prod = c₂ * q₂.prod) (htH : Nat.Coprime t ds.prod)
    (hL₁ : onGrp q₁ (fun v add =>
      quotListCheck v add (C * c₁) (Q + T * ((c₁ : ℤ) - 1)) (T * c₁) K t s L₁) = true)
    (hV₁ : onGrp q₁ (fun v add => decide (L₁.map (vecOf v add t (C * c₁)) = V₁)) = true)
    (hL₂ : onGrp q₂ (fun v add =>
      quotListCheck v add (C * c₂) (Q + T * ((c₂ : ℤ) - 1)) (T * c₂) K t s L₂) = true)
    (hV₂ : onGrp q₂ (fun v add => decide (L₂.map (vecOf v add t (C * c₂)) = V₂)) = true)
    (hall : onGrp ds (fun v add =>
      liftAll v add t C Q T (qIdx ds q₁, q₁.prod) (qIdx ds q₂, q₂.prod) V₁ V₂ L) = true) :
    @ListComplete (Grp ds) _ (Grp.fintype ds hds) (Grp.indexed ds hds) C Q T K t s L := by
  obtain ⟨hq₁, hL₁⟩ := onGrp_spec hL₁
  obtain ⟨hq₁', hV₁⟩ := onGrp_spec hV₁
  obtain ⟨hq₂, hL₂⟩ := onGrp_spec hL₂
  obtain ⟨hq₂', hV₂⟩ := onGrp_spec hV₂
  obtain ⟨hds', hall⟩ := onGrp_spec hall
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  let _ : Indexed (Grp ds) := Grp.indexed ds hds
  let _ : Fintype (Grp q₁) := Grp.fintype q₁ hq₁
  let _ : Indexed (Grp q₁) := Grp.indexed q₁ hq₁
  let _ : Fintype (Grp q₂) := Grp.fintype q₂ hq₂
  let _ : Indexed (Grp q₂) := Grp.indexed q₂ hq₂
  intro a hd ht hs
  rw [← size_grp q₁ hq₁, ← size_grp q₂ hq₂] at hall
  exact mem_of_lift (by rw [Grp.card_eq]; exact htH)
    (quot ds q₁ h₁) (quot_surjective ds q₁ h₁) (by rw [Grp.card_eq, Grp.card_eq, hc₁])
    (qIdx ds q₁) (qIdx_spec ds q₁ h₁ hds hq₁)
    (quot ds q₂ h₂) (quot_surjective ds q₂ h₂) (by rw [Grp.card_eq, Grp.card_eq, hc₂])
    (qIdx ds q₂) (qIdx_spec ds q₂ h₂ hds hq₂)
    hL₁ (of_decide_eq_true hV₁) hL₂ (of_decide_eq_true hV₂) hall hd ht hs

/-- A row `Grp ms` with fibres of size 2 onto `Grp ds`, `ε = as` nontrivial at `us ∈ ker`: no SDS
when the complete list of `t`-fixed channels of order 2 is empty. -/
theorem not_hasSDS_of_noTwistRow {ms ds as us : List ℕ} {k n t : ℕ} {lam r : ℤ}
    (hds : ∀ d ∈ ds, 0 < d) (hdv : Dvds ds ms) (hF : FormOk 2 as ms)
    (hu : quot ms ds hdv (Grp.ofList ms us) = 0) (hεu : form 2 as ms hF (Grp.ofList ms us) = 1)
    (hn : (n : ℤ) = k - lam) (hrow : CosetRow ms ds 2 n 0 t r)
    (hl : onGrp ds (fun v add => cycLabelsOK v add t) = true)
    (hL : @ListComplete (Grp ds) _ (Grp.fintype ds hds) (Grp.indexed ds hds) 2 n 0 n t r [])
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨-, hprod, hn', hcop, htH, hpf, hss⟩ := hrow
  obtain ⟨hds', hl⟩ := onGrp_spec hl
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  let _ : Indexed (Grp ds) := Grp.indexed ds hds
  have hφ := quot_surjective ms ds hdv
  have hcard : Fintype.card (Grp ms) = 2 * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  have hnn : ((n : ℤ) - 0).toNat = n := by simp
  rw [hnn] at hcop hpf
  have hn0 : 0 < n := by omega
  refine false_of_noTwist hD (quot ms ds hdv) hφ hcard (form 2 as ms hF) hu hεu hn hn0
    (by rw [Grp.card_eq]; exact hcop) (by rw [Grp.card_eq]; exact htH) (fun p hp hpn => ?_)
    (by simpa using hss) hl hL
  obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn)))
    (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
  exact ⟨f, Grp.nsmul_eq_of_mod ds hf⟩

/-- A row `Grp ms` with fibres of size 2 onto `Grp ds`, `λ ≥ 0`: no SDS when the complete lists
`Lc` (contractions, `CosetRow` for `(k, λ, s)`) and `Lx` (channels, `(n, 0, r)`) admit no pair and
shift meeting every column and the count `k` (`join1`). -/
theorem not_hasSDS_of_liftJoinRow {ms ds as us : List ℕ} {k n t : ℕ} {lam s r : ℤ}
    {Lc Lx : List (List ℕ)} (hds : ∀ d ∈ ds, 0 < d) (hdv : Dvds ds ms) (hF : FormOk 2 as ms)
    (hu : quot ms ds hdv (Grp.ofList ms us) = 0) (hεu : form 2 as ms hF (Grp.ofList ms us) = 1)
    (hn : (n : ℤ) = k - lam) (hrow : CosetRow ms ds 2 k lam t s)
    (hrow₂ : CosetRow ms ds 2 n 0 t r)
    (hl : onGrp ds (fun v add => cycLabelsOK v add t) = true)
    (hLc : @ListComplete (Grp ds) _ (Grp.fintype ds hds) (Grp.indexed ds hds) 2 (k + lam)
      (2 * lam) k t s Lc)
    (hLx : @ListComplete (Grp ds) _ (Grp.fintype ds hds) (Grp.indexed ds hds) 2 n 0 n t r Lx)
    (hj : onGrp ds (fun v add => join1 v add t 2 k Lc Lx) = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨-, hprod, -, -, -, -, hss⟩ := hrow
  obtain ⟨-, -, hn', hcop, htH, hpf, hss₂⟩ := hrow₂
  obtain ⟨hds', hl⟩ := onGrp_spec hl
  obtain ⟨hds'', hj⟩ := onGrp_spec hj
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  let _ : Indexed (Grp ds) := Grp.indexed ds hds
  have hφ := quot_surjective ms ds hdv
  have hcard : Fintype.card (Grp ms) = 2 * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  have hnn : ((n : ℤ) - 0).toNat = n := by simp
  rw [hnn] at hcop hpf
  have hn0 : 0 < n := by omega
  refine false_of_liftJoin hD (quot ms ds hdv) hφ hcard (form 2 as ms hF) hu hεu hn hn0
    (by rw [Grp.card_eq]; exact hcop) (by rw [Grp.card_eq]; exact htH) (fun p hp hpn => ?_)
    (by rw [hss, Grp.card_eq, hprod]; push_cast; ring) (by simpa using hss₂) hl hLc hLx hj
  obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn)))
    (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
  exact ⟨f, Grp.nsmul_eq_of_mod ds hf⟩

end OddFibre

end SignedDifferenceSets
