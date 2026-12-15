module

public import SignedDifferenceSets.HalvedJoin

/-!
# The halved join for `U = Z2² × Z(2^a)` (G2 angle 4, `r = 2`, R91)

`HalvedJoin` with two forms `ε₁, ε₂` independent on `ker ψ` (`ψ`'s fibres `c = 2C`): the halved
contraction `Z₀ = P / 2` and the halved twists `Zᵢ = Mᵢ / 2` (by `ε₁`, `ε₂`, `ε₁ + ε₂`) on
`ZMod r × K` are each `p`-fixed up to translation and sign (`halved_facts`, C9), so they lie in the
lists of `halfListCheck`; `P, M₁, M₂, M₃` are `KleinJoin`'s contraction and channels along
`G → ZMod r × K` (fibres `4C`), so they meet `fullPt C` at every point (`fullPt_channels`). No SDS
when `kleinJoinV` on the doubled list vectors finds no such choice (`false_of_halfQuad`); rows
`HalfQuadCert.not_hasSDS`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace HalvedJoin

open CosetSearch OrbitSearch KleinTomography KleinJoin Halving

/-- `ZMod (2r) × K → ZMod r × K`. -/
def halfMap (r : ℕ) (K : Type) [AddCommGroup K] : ZMod (r * 2) × K →+ ZMod r × K :=
  ((ZMod.castHom (dvd_mul_right r 2) (ZMod r)).toAddMonoidHom).prodMap (AddMonoidHom.id K)

/-- An entry's vector, doubled. -/
def dblVec (v : ℕ) (add : ℕ → ℕ → ℕ) (t c : ℕ) (us : List ℕ) : List ℤ :=
  (vecOf v add t c us).map (2 * ·)

theorem getD_dblVec {v : ℕ} {add : ℕ → ℕ → ℕ} {t c : ℕ} {us : List ℕ} {y : ℕ} (hy : y < v) :
    (dblVec v add t c us).getD y 0 = 2 * entryVal v add t c us y := by
  simp [dblVec, vecOf, List.getD_eq_getElem?_getD, hy]

theorem length_dblVec (v : ℕ) (add : ℕ → ℕ → ℕ) (t c : ℕ) (us : List ℕ) :
    (dblVec v add t c us).length = v := by
  simp [dblVec, vecOf]

section Facts

variable {G K : Type} [AddCommGroup G] [Fintype G] [AddCommGroup K] [Fintype K]

/-- G1 along `χ = halfMap ∘ ψ`: the contraction and every twist by a form that is `1` on
`ker ψ` are even; halved, they meet `VecDemands` with sums `±s₂` and `±m`. -/
theorem halved_facts [DecidableEq K] {r i c k : ℕ} {lam : ℤ} [NeZero (r * 2)] [NeZero r]
    {D : G → SignType}
    (hD : IsSDS k lam D) {ψ : G →+ ZMod (r * 2) × K} (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * 2) × K)) (hr : 0 < r) (hi : 0 < i)
    (hc : ∀ x : K, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hcert : CycloFacts 2 r)
    {s s₂ m Q t K₁ K₂ : ℤ} (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1))
    (hs₂ : s = 2 * s₂) (hQ : 4 * Q = k + lam * (2 * c - 1)) (ht : 2 * t = lam * c)
    (hm : 4 * (m * m) = k - lam) (hK₁ : (K₁ - s₂) % 2 = 0) (hK₁' : (k : ℤ) < 2 * K₁ + 4)
    (hK₂ : (K₂ - m) % 2 = 0) (hK₂' : (k : ℤ) < 2 * K₂ + 4) :
    Function.Surjective ((halfMap r K).comp ψ) ∧
      Fintype.card G = (2 * c) * Fintype.card (ZMod r × K) ∧
      (∀ y, (2 : ℤ) ∣ contract ((halfMap r K).comp ψ) D y) ∧
      VecDemands c Q t K₁ (fun y => contract ((halfMap r K).comp ψ) D y / 2) ∧
      (∑ y, contract ((halfMap r K).comp ψ) D y / 2 = s₂ ∨
        ∑ y, contract ((halfMap r K).comp ψ) D y / 2 = -s₂) ∧
      ∀ (ε : G →+ ZMod 2) (u : G), ψ u = 0 → ε u = 1 →
        (∀ y, (2 : ℤ) ∣ twist ε ((halfMap r K).comp ψ) D y) ∧
        VecDemands c (m * m) 0 K₂ (fun y => twist ε ((halfMap r K).comp ψ) D y / 2) ∧
        (∑ y, twist ε ((halfMap r K).comp ψ) D y / 2 = m ∨
          ∑ y, twist ε ((halfMap r K).comp ψ) D y / 2 = -m) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set ρ := halfMap r K with hρdef
  have hρ : Function.Surjective ρ := by
    rintro ⟨a, b⟩
    obtain ⟨a', ha'⟩ := ZMod.ringHom_surjective (ZMod.castHom (dvd_mul_right r 2) (ZMod r)) a
    exact ⟨(a', b), by simp [hρdef, halfMap, ha']⟩
  set w : ZMod (r * 2) × K := ((r : ZMod (r * 2)), 0) with hw
  have hrv : ((r : ℕ) : ZMod (r * 2)).val = r :=
    ZMod.val_cast_of_lt (lt_mul_of_one_lt_right hr one_lt_two)
  have hw0 : w ≠ 0 := by
    intro h
    have := congrArg (fun z => (Prod.fst z).val) h
    simp only [hw, Prod.fst_zero, ZMod.val_zero, hrv] at this
    omega
  have hρw : ρ w = 0 := by
    simp [hρdef, halfMap, hw]
  set χ := ρ.comp ψ with hχdef
  have hχ : Function.Surjective χ := hρ.comp hψ
  have hcardH : Fintype.card (ZMod (r * 2) × K) = 2 * Fintype.card (ZMod r × K) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  have hcard2 : Fintype.card G = (2 * c) * Fintype.card (ZMod r × K) := by
    rw [hcard, hcardH]; ring
  have hfibρ : ∀ h : ZMod (r * 2) × K,
      Finset.univ.filter (fun h' => ρ h' = ρ h) = {h, h + w} := by
    intro h
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [map_add, hρw]
    · have h2 := card_fibre_eq hρ hcardH (ρ h)
      rw [fibre] at h2
      rw [h2, Finset.card_pair (fun e => hw0 (by simpa using e.symm))]
  have hP : ∀ h, contract χ D (ρ h) = contract ψ D h + contract ψ D (h + w) := by
    intro h
    rw [hχdef, contract_comp, hfibρ h, Finset.sum_pair (fun e => hw0 (by simpa using e.symm))]
  have hdivP : ∀ h, (2 : ℤ) ∣ contract ψ D (h + w) - contract ψ D h := by
    rintro ⟨x, kk⟩
    have := Ma.dvd_contract_sub (b := 1) (e := 2) hψ hcard hr hi hc hn (by norm_num) hcert hD x kk
    simpa [hw] using this
  have hPeven : ∀ y, (2 : ℤ) ∣ contract χ D y := by
    intro y
    obtain ⟨h, rfl⟩ := hρ y
    obtain ⟨q, hq⟩ := hdivP h
    exact ⟨contract ψ D h + q, by rw [hP h]; linarith⟩
  have hfib := card_fibre_eq hχ hcard2
  have hc1 : 1 ≤ 2 * c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · have := (Fintype.card_pos : 0 < Fintype.card G)
      rw [hcard, h0, zero_mul] at this
      omega
    · omega
  obtain ⟨hd₁, hs₁⟩ := halve_demands (k := k) (t := t) (K₀ := K₁) (s₂ := s₂) hPeven
    (fun y => by have := abs_contract_le χ D y; rw [hfib] at this; exact_mod_cast this)
    (by
      rw [hD.contract_sq χ, hfib 0, Nat.cast_sub hc1, hQ]
      push_cast
      ring)
    (fun g hg => by
      rw [hD.contract_autocorr χ g hg, hfib]
      push_cast
      linear_combination (-2 : ℤ) * ht)
    (hD.sum_abs_contract_le χ)
    (by
      have e : ((2 * c : ℕ) : ℤ) * Fintype.card (ZMod r × K) = Fintype.card G := by
        rw [hcard2]; push_cast; ring
      rw [← sq, hD.sum_contract_sq χ hχ hcard2, e, ← hs, hs₂]
      ring)
    hK₁ hK₁'
  refine ⟨hχ, hcard2, hPeven, hd₁, hs₁, fun ε u hu hεu => ?_⟩
  have hχu : χ u = 0 := by rw [hχdef, AddMonoidHom.comp_apply, hu, map_zero]
  have hM : ∀ h, twist ε χ D (ρ h) = twist ε ψ D h + twist ε ψ D (h + w) := by
    intro h
    rw [hχdef, twist_comp, hfibρ h, Finset.sum_pair (fun e => hw0 (by simpa using e.symm))]
  have hdivM : ∀ h, (2 : ℤ) ∣ twist ε ψ D (h + w) - twist ε ψ D h := by
    rintro ⟨x, kk⟩
    have := Ma.dvd_sub_of_autocorr (p := 2) (b := 1) (e := 2) (μ := 0) hr hi hc hn
      (by norm_num) hcert (Y := twist ε ψ D)
      (fun g => by rw [add_zero]; exact twist_autocorr_of_isSDS hD ε ψ hu hεu g) x kk
    simpa [hw] using this
  have hMeven : ∀ y, (2 : ℤ) ∣ twist ε χ D y := by
    intro y
    obtain ⟨h, rfl⟩ := hρ y
    obtain ⟨q, hq⟩ := hdivM h
    exact ⟨twist ε ψ D h + q, by rw [hM h]; linarith⟩
  have habsM : ∑ y, |twist ε χ D y| ≤ k := by
    calc ∑ y, |twist ε χ D y|
        ≤ ∑ y, ∑ x ∈ fibre χ y, |bitSign (ε x) * (D x : ℤ)| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ = k := by
          simp only [abs_mul, abs_bitSign, one_mul]
          rw [sum_fibre, hD.sum_abs]
  obtain ⟨hd₂, hs₂'⟩ := halve_demands (k := k) (t := 0) (K₀ := K₂) (s₂ := m) hMeven
    (fun y => by have := abs_twist_le ε χ D y; rw [hfib] at this; exact_mod_cast this)
    (by rw [twist_sq_of_isSDS hD ε χ hχu hεu, ← hm])
    (fun g hg => by
      rw [twist_autocorr_of_isSDS hD ε χ hχu hεu g, ite_eq_right hg]
      ring)
    habsM
    (by rw [twist_sum_sq_of_isSDS hD ε χ hχu hεu, ← hm])
    hK₂ hK₂'
  exact ⟨hMeven, hd₂, hs₂'⟩

/-- The four-vector join (G3 for `|K| = 4`): no SDS when the lists of `halfListCheck` hold every
`p`-fixed halved contraction and halved twist and `kleinJoinV` on their doubled vectors finds no
choice meeting `fullPt C` (`ψ`'s fibres `c = 2C`, `ε₁, ε₂` independent on `ker ψ`). -/
theorem false_of_halfQuad {r i c C k : ℕ} {lam : ℤ} [NeZero (r * 2)] [NeZero r]
    [Indexed (ZMod r × K)] {D : G → SignType} (hD : IsSDS k lam D)
    {ψ : G →+ ZMod (r * 2) × K} (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * Fintype.card (ZMod (r * 2) × K)) (hcC : c = 2 * C)
    (hr : 0 < r) (hi : 0 < i) (hc : ∀ x : K, 2 ^ i • x = -x)
    (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hcert : CycloFacts 2 r) (ε₁ ε₂ : G →+ ZMod 2)
    {u₁ u₂ : G} (hu₁ : ψ u₁ = 0) (hu₂ : ψ u₂ = 0) (h₁₁ : ε₁ u₁ = 1) (h₂₁ : ε₂ u₁ = 0)
    (h₁₂ : ε₁ u₂ = 0) (h₂₂ : ε₂ u₂ = 1) {s s₂ m Q t K₁ K₂ : ℤ}
    (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) (hs₂ : s = 2 * s₂)
    (hQ : 4 * Q = k + lam * (2 * c - 1)) (ht : 2 * t = lam * c) (hm : 4 * (m * m) = k - lam)
    (hK₁ : (K₁ - s₂) % 2 = 0) (hK₁' : (k : ℤ) < 2 * K₁ + 4) (hK₂ : (K₂ - m) % 2 = 0)
    (hK₂' : (k : ℤ) < 2 * K₂ + 4) {p e : ℕ} (hp : p.Prime)
    (hpH : Nat.Coprime p (Fintype.card (ZMod r × K))) (he : m * m = (p : ℤ) ^ e)
    {L₁ L₂ : List (List ℕ)} {VL₁ VL₂ : List (List ℤ)}
    (h₁ : halfListCheck (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) c Q t K₁ p s₂
      L₁ = true)
    (h₂ : halfListCheck (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) c (m * m) 0
      K₂ p m L₂ = true)
    (hw₁ : L₁.map (dblVec (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) p c) = VL₁)
    (hw₂ : L₂.map (dblVec (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) p c) = VL₂)
    (hj : kleinJoinV (Indexed.size (ZMod r × K)) (Indexed.addIdx (ZMod r × K)) C VL₁ VL₂ =
      true) :
    False := by
  classical
  subst hw₁ hw₂
  obtain ⟨hχ, hcard2, hPeven, hd₀, hs₀, htw⟩ := halved_facts hD hψ hcard hr hi hc hn hcert hs
    hs₂ hQ ht hm hK₁ hK₁' hK₂ hK₂'
  set χ := (halfMap r K).comp ψ with hχdef
  have hχ0 : ∀ u, ψ u = 0 → χ u = 0 := fun u hu => by
    rw [hχdef, AddMonoidHom.comp_apply, hu, map_zero]
  have h₃₁ : (ε₁ + ε₂) u₁ = 1 := by rw [AddMonoidHom.add_apply, h₁₁, h₂₁, add_zero]
  obtain ⟨hM₁, hd₁, hs₁⟩ := htw ε₁ u₁ hu₁ h₁₁
  obtain ⟨hM₂, hd₂, hs₂'⟩ := htw ε₂ u₂ hu₂ h₂₂
  obtain ⟨hM₃, hd₃, hs₃⟩ := htw (ε₁ + ε₂) u₁ hu₁ h₃₁
  have heQ : Q - t = (p : ℤ) ^ e := by rw [← he]; linarith
  have heM : m * m - 0 = (p : ℤ) ^ e := by rw [sub_zero, he]
  have hsq (Z : ZMod r × K → ℤ) (s : ℤ) (h : ∑ x, Z x = s ∨ ∑ x, Z x = -s) :
      (∑ x, Z x) * (∑ x, Z x) = s * s := by
    rcases h with h | h <;> rw [h]
    ring
  obtain ⟨b₀, hb₀⟩ := exists_fixed_translate hd₀ hp hpH heQ
  obtain ⟨b₁, hb₁⟩ := exists_fixed_translate hd₁ hp hpH heM
  obtain ⟨b₂, hb₂⟩ := exists_fixed_translate hd₂ hp hpH heM
  obtain ⟨b₃, hb₃⟩ := exists_fixed_translate hd₃ hp hpH heM
  obtain ⟨e₀, he₀, σ₀, hσ₀, hv₀⟩ := exists_halfEntry h₁ hd₀ hb₀ (hsq _ _ hs₀)
  obtain ⟨e₁, he₁, σ₁, hσ₁, hv₁⟩ := exists_halfEntry h₂ hd₁ hb₁ (hsq _ _ hs₁)
  obtain ⟨e₂, he₂, σ₂, hσ₂, hv₂⟩ := exists_halfEntry h₂ hd₂ hb₂ (hsq _ _ hs₂')
  obtain ⟨e₃, he₃, σ₃, hσ₃, hv₃⟩ := exists_halfEntry h₂ hd₃ hb₃ (hsq _ _ hs₃)
  -- `Φ = (ε₁, ε₂, χ)`
  have hΦ : Function.Surjective (ε₁.prod (ε₂.prod χ)) := by
    rintro ⟨a, b, z⟩
    obtain ⟨g, rfl⟩ := hχ z
    refine ⟨g + (a - ε₁ g).val • u₁ + (b - ε₂ g).val • u₂, ?_⟩
    have e1 : ε₁ (g + (a - ε₁ g).val • u₁ + (b - ε₂ g).val • u₂) = a := by
      simp only [map_add, map_nsmul, h₁₁, h₁₂, smul_zero, add_zero, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val]
      ring
    have e2 : ε₂ (g + (a - ε₁ g).val • u₁ + (b - ε₂ g).val • u₂) = b := by
      simp only [map_add, map_nsmul, h₂₁, h₂₂, smul_zero, add_zero, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val]
      ring
    have e3 : χ (g + (a - ε₁ g).val • u₁ + (b - ε₂ g).val • u₂) = χ g := by
      simp only [map_add, map_nsmul, hχ0 u₁ hu₁, hχ0 u₂ hu₂, smul_zero, add_zero]
    simp only [AddMonoidHom.prod_apply, e1, e2, e3]
  have hcardΦ : Fintype.card G = C * Fintype.card (ZMod 2 × ZMod 2 × (ZMod r × K)) := by
    rw [hcard2, hcC]
    simp only [Fintype.card_prod, ZMod.card]
    ring
  have hsg : ∀ σ σ' : ℤ, (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) → σ * σ' = 1 ∨ σ * σ' = -1 := by
    rintro σ σ' (rfl | rfl) (rfl | rfl) <;> norm_num
  have hpt : ∀ σ' a : ℤ, (σ' = 1 ∨ σ' = -1) → (2 : ℤ) ∣ a →
      σ₀ * σ' * (2 * (σ' * (a / 2))) = σ₀ * a := by
    rintro σ' a hσ' ⟨q, rfl⟩
    rw [Int.mul_ediv_cancel_left q two_ne_zero]
    rcases hσ' with rfl | rfl <;> ring
  have hpt₀ : ∀ a : ℤ, (2 : ℤ) ∣ a → 2 * (σ₀ * (a / 2)) = σ₀ * a := by
    rintro a ⟨q, rfl⟩
    rw [Int.mul_ediv_cancel_left q two_ne_zero]
    ring
  refine false_of_kleinJoinV hj (List.mem_map_of_mem he₀) (length_dblVec _ _ _ _ _)
    (List.mem_map_of_mem he₁) (List.mem_map_of_mem he₂) (List.mem_map_of_mem he₃)
    (Indexed.equiv (b₀ - b₁)).isLt (Indexed.equiv (b₀ - b₂)).isLt
    (Indexed.equiv (b₀ - b₃)).isLt (hsg σ₀ σ₁ hσ₀ hσ₁) (hsg σ₀ σ₂ hσ₀ hσ₂)
    (hsg σ₀ σ₃ hσ₀ hσ₃) fun y hy => ?_
  obtain ⟨x, rfl⟩ := exists_equiv_eq hy
  rw [getD_dblVec hy, getD_dblVec (addIdx_lt hy (Indexed.equiv _).isLt),
    getD_dblVec (addIdx_lt hy (Indexed.equiv _).isLt),
    getD_dblVec (addIdx_lt hy (Indexed.equiv _).isLt), ← Indexed.equiv_add, ← Indexed.equiv_add,
    ← Indexed.equiv_add, hv₀, hv₁, hv₂, hv₃, show x + (b₀ - b₁) + b₁ = x + b₀ by abel,
    show x + (b₀ - b₂) + b₂ = x + b₀ by abel, show x + (b₀ - b₃) + b₃ = x + b₀ by abel]
  rw [hpt₀ _ (hPeven _), hpt _ _ hσ₁ (hM₁ _), hpt _ _ hσ₂ (hM₂ _), hpt _ _ hσ₃ (hM₃ _),
    fullPt_sign hσ₀]
  exact fullPt_channels ε₁ ε₂ χ D hΦ hcardΦ (x + b₀)

end Facts

end HalvedJoin

open HalvedJoin KleinJoin

/-! ### Rows -/

/-- A four-vector certificate: the halving certificate, two forms `as₁, as₂` with elements
`us₁, us₂` of `ker ψ` (`εᵢ uⱼ = δᵢⱼ`), `m` with `4m² = n`, and the bound `K₂`. -/
structure HalfQuadCert where
  hv : HalvingCert
  as₁ : List ℕ
  as₂ : List ℕ
  us₁ : List ℕ
  us₂ : List ℕ
  m : ℤ
  K₂ : ℤ
  deriving DecidableEq

/-- `ψ`'s value at `us` vanishes. -/
def HalfQuadCert.Ker (w : Row) (h : HalfQuadCert) (us : List ℕ) : Prop :=
  Grp.ofList (h.hv.ev.r * 2 :: h.hv.ev.ks)
    (evalMap w.ms us (h.hv.ev.r * 2 :: h.hv.ev.ks) h.hv.ev.A) = 0

/-- The hypotheses on the row (all but the lists and the join). -/
def HalfQuadCert.Ok (w : Row) (h : HalfQuadCert) : Prop :=
  h.hv.Ok w ∧ FormOk 2 h.as₁ w.ms ∧ FormOk 2 h.as₂ w.ms ∧ h.Ker w h.us₁ ∧ h.Ker w h.us₂ ∧
    ((dotL w.ms h.as₁ h.us₁ : ℕ) : ZMod 2) = 1 ∧ ((dotL w.ms h.as₂ h.us₁ : ℕ) : ZMod 2) = 0 ∧
    ((dotL w.ms h.as₁ h.us₂ : ℕ) : ZMod 2) = 0 ∧ ((dotL w.ms h.as₂ h.us₂ : ℕ) : ZMod 2) = 1 ∧
    4 * (h.m * h.m) = w.k - w.lam ∧ h.m * h.m = (h.hv.p : ℤ) ^ h.hv.e ∧
    (h.K₂ - h.m) % 2 = 0 ∧ (w.k : ℤ) < 2 * h.K₂ + 4 ∧ h.hv.ev.c w % 2 = 0

instance HalfQuadCert.instDecidableOk (w : Row) (h : HalfQuadCert) : Decidable (h.Ok w) := by
  unfold HalfQuadCert.Ok HalfQuadCert.Ker; infer_instance

/-- The list of `p`-fixed halved contractions on `Grp (r :: ks)`. -/
def HalfQuadCert.list₁ (w : Row) (h : HalfQuadCert) (L : List (List ℕ)) : Bool :=
  onGrp (h.hv.ev.r :: h.hv.ev.ks) fun n add =>
    halfListCheck n add (h.hv.ev.c w) (h.hv.Q w) (h.hv.T w) h.hv.ev.K h.hv.p (h.hv.ev.s / 2) L

/-- The list of `p`-fixed halved twists on `Grp (r :: ks)`. -/
def HalfQuadCert.list₂ (h : HalfQuadCert) (c : ℕ) (L : List (List ℕ)) : Bool :=
  onGrp (h.hv.ev.r :: h.hv.ev.ks) fun n add =>
    halfListCheck n add c (h.m * h.m) 0 h.K₂ h.hv.p h.m L

/-- The doubled vectors of a list's entries. -/
def HalfQuadCert.vecs (h : HalfQuadCert) (c : ℕ) (L : List (List ℕ)) (VL : List (List ℤ)) : Bool :=
  onGrp (h.hv.ev.r :: h.hv.ev.ks) fun n add => decide (L.map (dblVec n add h.hv.p c) = VL)

/-- The four-vector join on the doubled vectors. -/
def HalfQuadCert.join (h : HalfQuadCert) (c : ℕ) (VL₁ VL₂ : List (List ℤ)) : Bool :=
  onGrp (h.hv.ev.r :: h.hv.ev.ks) fun n add => kleinJoinV n add ((c / 2 : ℕ) : ℤ) VL₁ VL₂

/-- The join, one halved contraction at a time (one declaration each). -/
theorem HalfQuadCert.join_cons {h : HalfQuadCert} {c : ℕ} {a : List ℤ} {l VL₂ : List (List ℤ)}
    (h₁ : h.join c [a] VL₂ = true) (h₂ : h.join c l VL₂ = true) : h.join c (a :: l) VL₂ = true := by
  unfold HalfQuadCert.join at h₁ h₂ ⊢
  obtain ⟨hds, h₁⟩ := onGrp_spec h₁
  obtain ⟨hds₂, h₂⟩ := onGrp_spec h₂
  simp only [onGrp, dite_eq_left hds]
  simp only [kleinJoinV, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

/-- A row the four-vector halved join kills has no SDS, whatever `Fintype` instance its group
carries. -/
theorem HalfQuadCert.not_hasSDS {w : Row} {h : HalfQuadCert} (hok : h.Ok w)
    {L₁ L₂ : List (List ℕ)} {VL₁ VL₂ : List (List ℤ)} (h₁ : h.list₁ w L₁ = true)
    (h₂ : h.list₂ (h.hv.ev.c w) L₂ = true) (hv₁ : h.vecs (h.hv.ev.c w) L₁ VL₁ = true)
    (hv₂ : h.vecs (h.hv.ev.c w) L₂ VL₂ = true) (hj : h.join (h.hv.ev.c w) VL₁ VL₂ = true)
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  rintro ⟨D, hD⟩
  obtain ⟨⟨⟨hr, hi, -, hne, hks, hmap, hsurj, hprod, hn, hs, hs2, hQ, ht, hK1, hK2, hpair⟩,
    hp, hpH, -⟩, hF₁, hF₂, hu₁, hu₂, h₁₁, h₂₁, h₁₂, h₂₂, hm, he, hK₂, hK₂', hce⟩ := hok
  unfold HalfQuadCert.Ker at hu₁ hu₂
  unfold HalfQuadCert.list₁ HalvingCert.Q HalvingCert.T at h₁
  unfold HalfQuadCert.list₂ at h₂
  unfold HalfQuadCert.vecs at hv₁ hv₂
  unfold HalfQuadCert.join at hj
  obtain ⟨hpos, h₁⟩ := onGrp_spec h₁
  unfold onGrp at h₂ hv₁ hv₂ hj
  rw [dite_eq_left hpos] at h₂ hv₁ hv₂ hj
  unfold EvenCert.c at hQ ht h₁ h₂ hv₁ hv₂ hj hce
  generalize hL : h.hv.ev.ks = L at hne hks hmap hsurj hprod hpos hQ ht hpH h₁ h₂ hv₁ hv₂ hj
  rw [hL] at hu₁ hu₂ hce
  obtain ⟨k₀, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  have : NeZero (h.hv.ev.r * 2) := ⟨(Nat.mul_pos hr two_pos).ne'⟩
  have : NeZero h.hv.ev.r := ⟨hr.ne'⟩
  let _ : Fintype (Grp (k₀ :: ks)) :=
    Grp.fintype _ fun d hd => Nat.pos_of_dvd_of_pos (hks d hd) (by positivity)
  let _ : Indexed (ZMod h.hv.ev.r × Grp (k₀ :: ks)) := Grp.indexed (h.hv.ev.r :: k₀ :: ks) hpos
  let φ : Grp w.ms →+ ZMod (h.hv.ev.r * 2) × Grp (k₀ :: ks) :=
    linMap w.ms (h.hv.ev.r * 2 :: k₀ :: ks) h.hv.ev.A hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcard : Fintype.card (Grp w.ms) = w.ms.prod / (h.hv.ev.r * 2 * (k₀ :: ks).prod) *
      Fintype.card (ZMod (h.hv.ev.r * 2) × Grp (k₀ :: ks)) := by
    rw [Fintype.card_prod, ZMod.card, Grp.card_eq, Grp.card_eq, Nat.div_mul_cancel hprod]
  have hconj (x : Grp (k₀ :: ks)) : 2 ^ h.hv.ev.i • x = -x := by
    have := Grp.nsmul_eq_zero (N := 2 ^ h.hv.ev.i + 1) (k₀ :: ks) hks x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hpH' : Nat.Coprime h.hv.p (Fintype.card (ZMod h.hv.ev.r × Grp (k₀ :: ks))) := by
    rw [Fintype.card_prod, ZMod.card, Grp.card_eq]
    exact hpH
  have hφ₁ : φ (Grp.ofList w.ms h.us₁) = 0 := by rw [linMap_ofList]; exact hu₁
  have hφ₂ : φ (Grp.ofList w.ms h.us₂) = 0 := by rw [linMap_ofList]; exact hu₂
  have hε (as us : List ℕ) (hF : FormOk 2 as w.ms) :
      form 2 as w.ms hF (Grp.ofList w.ms us) = ((dotL w.ms as us : ℕ) : ZMod 2) :=
    form_ofList 2 as w.ms hF us
  have hcC : w.ms.prod / (h.hv.ev.r * 2 * (k₀ :: ks).prod) =
      2 * (w.ms.prod / (h.hv.ev.r * 2 * (k₀ :: ks).prod) / 2) := by omega
  exact false_of_halfQuad hD hφ hcard hcC hr hi hconj hn
    (MaRows.cycloFacts_of_mem_maPairs hpair) (form 2 h.as₁ w.ms hF₁) (form 2 h.as₂ w.ms hF₂)
    hφ₁ hφ₂ (by rw [hε]; exact h₁₁) (by rw [hε]; exact h₂₁) (by rw [hε]; exact h₁₂)
    (by rw [hε]; exact h₂₂) (s := h.hv.ev.s) (s₂ := h.hv.ev.s / 2) (K₁ := h.hv.ev.K)
    (by rw [hs, Grp.card_eq]) (by omega) (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hQ))
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero ht)) hm hK1 hK2 hK₂ hK₂' hp hpH' he h₁ h₂
    (of_decide_eq_true hv₁) (of_decide_eq_true hv₂) hj

end SignedDifferenceSets
