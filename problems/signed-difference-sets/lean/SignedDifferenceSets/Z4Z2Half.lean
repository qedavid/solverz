module

public import SignedDifferenceSets.Z4Z2Join
public import SignedDifferenceSets.MaDescent

/-!
# The order-8 join on `Z4 × Z2 × V` with halved channel differences (R87 E1, C89)

`Z4Z2Join`'s order-4 level lists `Δ = F(· + 2v) − F` for a channel `φ : G → ZMod M`, `M = 4v`.
With `v` odd, `2` self-conjugate on `ZMod v` and `4 ∣ k − λ`, Ma's step (`Ma.dvd_contract_sub`,
`r = p = 2`, on `ZMod 4 × ZMod v ≅ ZMod M`) makes `Δ` even (`IsSDS.even_delta`). So `E = Δ / 2`
has autocorrelation `tgt (n / 4)` and `|E| ≤ c` (fibres `c`), and the same Tan classes (C82) and
list search (`searchL`) run on `E` with bound `c` and `n / 4` (`IsSDS.exists_listed_half`):
entries `c + E`, doubled (`dbl`) for the join. `false_of_z4z2_of_listed` is `false_of_z4z2` with
the lists as a hypothesis; rows: `not_hasSDS_of_z4z2RowHalf`.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace Z4Z2Join

/-- Every entry doubled. -/
def dbl (LD : List (List ℕ)) : List (List ℕ) := LD.map fun d => d.map (2 * ·)

theorem getD_dbl (d : List ℕ) (x : ℕ) : (d.map (2 * ·)).getD x 0 = 2 * d.getD x 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases d[x]? <;> rfl

theorem length_dbl {M : ℕ} {LD : List (List ℕ)} (h : ∀ d ∈ LD, d.length = M) :
    ∀ d ∈ dbl LD, d.length = M := by
  simp only [dbl, List.mem_map]
  rintro _ ⟨d, hd, rfl⟩
  rw [List.length_map, h d hd]

/-- `v ∣ 2^i + 1`: `2` is self-conjugate on `ZMod v`. -/
theorem selfConj_of_mod {v i : ℕ} (h : (2 ^ i + 1) % v = 0) (x : ZMod v) : 2 ^ i • x = -x := by
  have h' : ((2 ^ i + 1 : ℕ) : ZMod v) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h
  rw [nsmul_eq_mul]
  push_cast at h' ⊢
  linear_combination x * h'

end Z4Z2Join

open Z4Z2Join ChannelPowSearch

variable {G : Type} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- **`Δ` is even** (Ma's step on `ZMod 4 × ZMod v`, R87 E1): `φ : G → ZMod M` onto with fibres
`c`, `M = 4v`, `v` odd, `2` self-conjugate on `ZMod v`, `4 ∣ k − λ`. -/
theorem IsSDS.even_delta (hD : IsSDS k lam D) {v M c i : ℕ} [NeZero M] (hM : M = 4 * v)
    (hv : v % 2 = 1) (φ : G →+ ZMod M) (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * M) (hi : 0 < i) (hc : ∀ x : ZMod v, 2 ^ i • x = -x)
    (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam) (x : ZMod M) :
    (2 : ℤ) ∣ ChannelPowSearch.delta (contract φ D) ((2 * v : ℕ) : ZMod M) x := by
  classical
  subst hM
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NeZero (2 * 2) := ⟨by norm_num⟩
  have : NeZero v := ⟨by omega⟩
  have hco : Nat.Coprime 4 v := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact Nat.coprime_two_left.2 (Nat.odd_iff.2 hv)
  set χ := ZMod.chineseRemainder hco with hχ
  set φ' : G →+ ZMod (2 * 2) × ZMod v :=
    ((χ : ZMod (4 * v) ≃+* ZMod 4 × ZMod v) : ZMod (4 * v) →+ ZMod 4 × ZMod v).comp φ with hφ'
  have hφ's : Function.Surjective φ' := χ.surjective.comp hφ
  have hcard' : Fintype.card G = c * Fintype.card (ZMod (2 * 2) × ZMod v) := by
    rw [hcard, Fintype.card_prod, ZMod.card, ZMod.card]
  have hcon : ∀ z, contract φ' D (χ z) = contract φ D z := fun z => by
    simp only [hφ', contract, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_ofClass,
      χ.injective.eq_iff]
  have h4 : ((2 * v : ℕ) : ZMod 4) = 2 := by
    rw [show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) by norm_num, ZMod.natCast_eq_natCast_iff']
    omega
  have hv0 : ((2 * v : ℕ) : ZMod v) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact dvd_mul_left v 2
  have hs : χ (x + ((2 * v : ℕ) : ZMod (4 * v))) =
      ((χ x).1 + ((2 : ℕ) : ZMod (2 * 2)), (χ x).2) := by
    rw [map_add, map_natCast, Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_add, Prod.fst_natCast, h4]; rfl
    · rw [Prod.snd_add, Prod.snd_natCast, hv0, add_zero]
  have hMa := Ma.dvd_contract_sub (p := 2) (r := 2) (e := 2) (b := 1) hφ's hcard' (by norm_num)
    hi hc hn (by norm_num) MaRows.cycloFactsP2R2 hD (χ x).1 (χ x).2
  rw [ChannelPowSearch.delta, ← hcon, ← hcon, hs]
  simpa using hMa

/-- **The halved channel difference is listed.** As `IsSDS.exists_listed`, with `Δ` even and
`k − λ = 4n'`: the classes close by the list search on `E = Δ / 2` (bound `c`, `n'`), and some
translate of `Δ` is `2d − 2c` for an entry `d ∈ LD`. -/
theorem IsSDS.exists_listed_half (hD : IsSDS k lam D) {m : ℕ} [NeZero m] (φ : G →+ ZMod m)
    (hφ : Function.Surjective φ) {c : ℕ} (hcard : Fintype.card G = c * m)
    {p b w s T₁ L₁ T₂ L₂ u n' : ℕ} {R₁ : List (ℕ × Bool)} {certs : List Cert}
    {LD : List (List ℕ)} (hn' : (k : ℤ) - lam = 4 * n')
    (heven : ∀ x, (2 : ℤ) ∣ ChannelPowSearch.delta (contract φ D) (s : ZMod m) x)
    (h : ChanList m k lam p b w s T₁ L₁ T₂ L₂ u R₁ certs)
    (hcert : ∀ ct ∈ certs, CertLOK m c n' s T₁ T₂ (p == 2) LD ct) :
    ∃ e : ZMod m, ∃ d ∈ LD, ∀ x < m, 2 * ((d.getD x 0 : ℕ) : ℤ) = ((2 * c : ℕ) : ℤ) +
      ChannelPowSearch.delta (contract φ D) (s : ZMod m) ((x : ZMod m) + e) := by
  obtain ⟨hp, hm, hs, hs0, hn, hnw, hc1, hc2, hL1, hL2, hT1s, hT2s, hu, hk1, hk2, hp2, hcov⟩ := h
  have : Fact p.Prime := ⟨hp.prime⟩
  have hcardH : Fintype.card G = c * Fintype.card (ZMod m) := by
    rw [ZMod.card]; exact hcard
  set n := ((k : ℤ) - lam).toNat with hndef
  have hnZ : (n : ℤ) = (k : ℤ) - lam := Int.toNat_of_nonneg hn.le
  have hnpos : 0 < n := by omega
  have hn'pos : 0 < n' := by omega
  set F := contract φ D
  have hFb : ∀ x, |F x| ≤ c := fun x => by
    have := abs_contract_le φ D x; rwa [card_fibre_eq hφ hcardH] at this
  have hF := hD.contract_autocorr_toNat φ hφ hcard hn
  set Δ := ChannelPowSearch.delta F (s : ZMod m) with hΔ
  have hA : ∀ g, ∑ x, Δ x * Δ (x + g) = tgt n (s : ZMod m) g := delta_autocorr hF _
  have hs0' : (s : ZMod m) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]; exact hs0
  have hq : ∀ T, KronOK m T n → ∀ hco : Nat.Coprime T m, ∀ q : ℕ, q.Prime →
      (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ m ∧ ((ZMod.unitOfCoprime T hco : (ZMod m)ˣ) : ZMod m).val ≡ q ^ e
        [MOD m / q ^ a] := fun T hK hco q hq' hqn => by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    exact hK.spec hnpos hq' (by rw [← hnZ] at hqn; exact_mod_cast hqn)
  have tw : ∀ T, KronOK m T n → (hco : Nat.Coprime T m) → T * s % m = s % m →
      ∃ b < m, ∃ ng : Bool, Holds Δ T b ng := fun T hK hco hTs => by
    have hP := hD.twistProfile (p := p) (b := b) (w := w) (c := c) hm hs φ hφ hcard hn hnw
      (ZMod.unitOfCoprime T hco) (hq T hK hco)
    rw [ZMod.coe_unitOfCoprime] at hP
    have hTs' : (T : ZMod m) * s = s := by
      have := natCast_eq_of_mod (m := m) hTs; push_cast at this; exact this
    exact holds_of_twist hTs' hP
  obtain ⟨b₁, hb₁, n₁, h₁⟩ := tw T₁ hk1 hc1 hT1s
  obtain ⟨b₂, -, n₂, h₂⟩ := tw T₂ hk2 hc2 hT2s
  have hfl : (p == 2) = true → Holds Δ 1 s true := fun h2 x => by
    have hss : (s : ZMod m) + s = 0 := by
      have := natCast_eq_of_mod (m := m) (a := 2 * s) (b := 0)
        (by rw [hp2 (beq_iff_eq.1 h2), Nat.zero_mod])
      push_cast at this; linear_combination this
    change ChannelPowSearch.delta F (s : ZMod m) (((1 : ℕ) : ZMod m) * x + s) =
      sgn true * ChannelPowSearch.delta F s x
    rw [Nat.cast_one, one_mul, delta_add_self hss]; simp [sgn]
  have hpow : ∀ T L, T ^ L % m = 1 % m → (T : ZMod m) ^ L = 1 := fun T L h => by
    have := natCast_eq_of_mod (m := m) h; push_cast at this; exact this
  have hu' : (T₁ : ZMod m) * T₂ * u = 1 := by
    have := natCast_eq_of_mod (m := m) hu; push_cast at this; exact this
  -- the halved difference
  have heven' : ∀ x, ∃ q, Δ x = 2 * q := heven
  choose E hE using heven'
  have hlift : ∀ {T b' : ℕ} {ng : Bool}, Holds Δ T b' ng → Holds E T b' ng := fun h x =>
    mul_left_cancel₀ (two_ne_zero' ℤ) (by rw [← hE, h x, hE]; ring)
  have hAE : ∀ g, ∑ x, E x * E (x + g) = tgt n' (s : ZMod m) g := fun g => by
    have h4 := hA g
    simp only [hE] at h4
    have e4 : ∑ x, 2 * E x * (2 * E (x + g)) = 4 * ∑ x, E x * E (x + g) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have t4 : tgt n (s : ZMod m) g = 4 * tgt n' (s : ZMod m) g := by
      simp only [tgt]; rw [hnZ, hn']; ring
    rw [e4, t4] at h4
    linarith
  have hEsum : ∑ x, E x = 0 := by
    have h0 : ∑ x, Δ x = 0 := delta_sum F (s : ZMod m)
    simp only [hE, ← Finset.mul_sum] at h0
    linarith
  have hEb : ∀ x, |E x| ≤ c := fun x => by
    have h0 : |Δ x| ≤ ((2 * c : ℕ) : ℤ) := by push_cast; exact abs_delta_le hFb _ _
    rw [hE, abs_le] at h0
    rw [abs_le]; push_cast at h0; constructor <;> linarith [h0.1, h0.2]
  obtain ⟨e, ct, hct, hgen⟩ := exists_class hn'pos hs0' hAE (fun h2 => hlift (hfl h2))
    (hlift h₁) (hlift h₂) hb₁ (hpow _ _ hL1) (hpow _ _ hL2) hu' hcov
  obtain ⟨horb, hk, hsearch⟩ := hcert ct hct
  have hA' : ∀ g, ∑ x, E (x + e) * E (x + g + e) = tgt n' (s : ZMod m) g := fun g => by
    rw [← hAE g, ← sum_add_right (fun x => E x * E (x + g)) e]
    exact sum_congr rfl fun x _ => by rw [add_right_comm]
  have hsum' : ∑ x, E (x + e) = 0 := by
    rw [sum_add_right (fun x => E x) e]; exact hEsum
  have hb' : ∀ x, |E (x + e)| ≤ (c : ℤ) := fun x => hEb _
  obtain ⟨d, hd, hdv⟩ := mem_of_searchL (D := fun x => E (x + e)) hs0' hA' hsum' hb' hgen horb hk
    hsearch
  refine ⟨e, d, hd, fun x hx => ?_⟩
  rw [hdv x hx, hE]
  push_cast
  ring

open KleinJoin CosetSearch KleinTomography Klein3 in
/-- `false_of_z4z2` with the order-4 lists as a hypothesis: some translate of every channel
difference of a channel onto `ZMod M` is `d − 4c` for an entry `d ∈ LD`. -/
theorem false_of_z4z2_of_listed (hD : IsSDS k lam D) {v M : ℕ} [NeZero v] [NeZero M]
    (hM : M = 4 * v)
    (φ₁ : G →+ ZMod M) (ε : G →+ ZMod 2) (hΦ : Function.Surjective (ε.prod φ₁)) {c : ℕ}
    (hcard : Fintype.card G = c * (2 * M))
    (π : ZMod M →+ ZMod v) (par : ZMod M →+ ZMod 2) (j : ZMod 2 →+ ZMod M)
    (hK : ∀ d, π d = 0 ∧ par d = 0 ↔ d = 0 ∨ d = ((2 * v : ℕ) : ZMod M))
    (hs0 : ((2 * v : ℕ) : ZMod M) ≠ 0) (hj1 : j 1 = ((2 * v : ℕ) : ZMod M))
    (hpar : ∀ y : ZMod M, bitSign (par y) = sgY y.val)
    (hπv : ∀ y : ZMod M, (π y).val = y.val % v)
    (hpp : ∀ e z, ∃ y, par y = e ∧ π y = z)
    {n : ℕ} (hn : (n : ℤ) = k - lam) (hn0 : 0 < n) (hlam : 0 ≤ lam) (hcop : Nat.Coprime v n)
    {t : ℕ} (htH : Nat.Coprime t v)
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, ∀ x : ZMod v, t • x = p ^ f • x) {s₀ s₂ : ℤ}
    (hs : s₀ * s₀ = k + lam * (((8 * c : ℕ) : ℤ) * Fintype.card (ZMod v) - 1))
    (hs₂ : s₂ * s₂ = n) {L0 L1 : List (List ℕ)}
    (hc : cosetListCheck (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) (8 * c) k lam t s₀ L0 =
      true)
    (hx : cosetListCheck (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) (8 * c) n 0 t s₂ L1 =
      true)
    {VL0 VL1 A : List (List ℤ)}
    (hv0 : L0.map (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c)) = VL0)
    (hv1 : L1.map (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c)) = VL1)
    (hA : cands (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) VL1 = A)
    {LD : List (List ℕ)}
    (hlist : ∀ φ : G →+ ZMod M, Function.Surjective φ → ∃ e : ZMod M, ∃ d ∈ LD, ∀ x < M,
      ((d.getD x 0 : ℕ) : ℤ) = ((2 * (2 * c) : ℕ) : ℤ) +
        ChannelPowSearch.delta (contract φ D) ((2 * v : ℕ) : ZMod M) ((x : ZMod M) + e))
    {CC : List (List ℤ)} (hCC : rots M (2 * (2 * c)) LD = CC) (hLD : ∀ d ∈ LD, d.length = M)
    {BkR BkC BkD : List (ℕ × List (List ℤ))}
    (hj : ∀ E₀ ∈ VL0, joinZ c v M E₀ A CC BkR BkC BkD = true) : False := by
  classical
  set s : ZMod M := ((2 * v : ℕ) : ZMod M) with hsdef
  have hss : s + s = 0 := by
    rw [hsdef, ← Nat.cast_add, show 2 * v + 2 * v = M by omega, ZMod.natCast_self]
  set ψ := π.comp φ₁ with hψdef
  set ε₁ := par.comp φ₁ with hε₁def
  set φ₂ := φ₁ + j.comp ε with hφ₂def
  have pre : ∀ e y, ∃ x, ε x = e ∧ φ₁ x = y := fun e y => by
    obtain ⟨x, hx⟩ := hΦ (e, y)
    exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  have hφ₁ : Function.Surjective φ₁ := fun y => by
    obtain ⟨x, -, hx⟩ := pre 0 y; exact ⟨x, hx⟩
  have hφ₂ : Function.Surjective φ₂ := fun y => by
    obtain ⟨x, h0, hx⟩ := pre 0 y
    exact ⟨x, by simp [hφ₂def, h0, hx]⟩
  have hψ : Function.Surjective ψ := fun z => by
    obtain ⟨y, -, hy⟩ := hpp 0 z
    obtain ⟨x, -, hx⟩ := pre 0 y
    exact ⟨x, by simp [hψdef, hx, hy]⟩
  have hΦK : Function.Surjective (ε₁.prod (ε.prod ψ)) := by
    rintro ⟨e1, e, z⟩
    obtain ⟨y, hy1, hy2⟩ := hpp e1 z
    obtain ⟨x, hx1, hx2⟩ := pre e y
    exact ⟨x, by simp [hε₁def, hψdef, hx1, hx2, hy1, hy2]⟩
  have hcM : Fintype.card G = (2 * c) * M := by rw [hcard]; ring
  have hcard8 : Fintype.card G = (8 * c) * Fintype.card (ZMod v) := by
    rw [hcard, ZMod.card, hM]; ring
  have hcardK : Fintype.card G = (2 * c) * Fintype.card (ZMod 2 × ZMod 2 × ZMod v) := by
    rw [hcard, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, hM]; ring
  have hcardΦ : Fintype.card G = c * Fintype.card (ZMod 2 × ZMod M) := by
    rw [hcard, Fintype.card_prod, ZMod.card, ZMod.card]
  -- the real level, as in `Klein3`
  have hn0' : (k : ℤ) - lam ≠ 0 := by rw [← hn]; exact_mod_cast hn0.ne'
  have hcop' : IsCoprime (Fintype.card (ZMod v) : ℤ) ((k : ℤ) - lam) := by
    rw [← hn, ZMod.card]; exact Nat.isCoprime_iff_coprime.2 hcop
  have ht' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam →
      ∃ f : ℕ, ∀ x : ZMod v, t • x = p ^ f • x :=
    fun p hp hpn => ht p hp (by rw [← hn] at hpn; exact_mod_cast hpn)
  have htH' : Nat.Coprime t (Fintype.card (ZMod v)) := by rw [ZMod.card]; exact htH
  have hfib := card_fibre_eq hψ hcard8
  have hda : Demands (8 * c) k lam (contract ψ D) :=
    { bound := fun h => by have := abs_contract_le ψ D h; rwa [hfib] at this
      sq := by
        have hc1 : 1 ≤ 8 * c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · have := (Fintype.card_pos : 0 < Fintype.card G)
            rw [hcard, h0] at this
            simp at this
          · omega
        rw [hD.contract_sq ψ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
      corr := fun g hg => by rw [hD.contract_autocorr ψ g hg, hfib]
      abs := hD.sum_abs_contract_le ψ
      parity := hD.sum_abs_contract_parity ψ }
  have hma : (k : ℤ) ≤ ∑ h, maxMarked ((8 * c : ℕ) : ℤ) (contract ψ D h) := by
    rw [← hD.sum_marked ψ]
    refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
    have := marked_le_card ψ D h
    rw [hfib] at this
    exact_mod_cast this
  obtain ⟨b₀, hb₀⟩ := hD.exists_translate_fixed_contract' ψ hψ hcard8 hn0' hcop'
  have hsa : (∑ h, contract ψ D h) * (∑ h, contract ψ D h) = s₀ * s₀ := by
    rw [← sq, hD.sum_contract_sq ψ hψ hcard8, hs]
  obtain ⟨e₀, he₀, σ₀, hσ₀, hv₀⟩ := exists_entry (H := ZMod v) hc hda hma (hb₀ t htH' ht') hsa
  have chan : ∀ (ε' : G →+ ZMod 2) (u : G), ψ u = 0 → ε' u = 1 →
      ∃ e ∈ L1, ∃ b : ZMod v, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ x : ZMod v,
        entryVal (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e
          (Indexed.equiv x) = σ * twist ε' ψ D (x + b) := by
    intro ε' u hu hεu
    have hdx : Demands (8 * c) n 0 (twist ε' ψ D) := twist_demands hD ε' ψ hψ hcard8 hu hεu hn
    have hmx := twist_le_sum_maxMarked hD ε' ψ hψ hcard8 hn hlam
    obtain ⟨b₁, hb₁⟩ := hD.exists_translate_fixed_twist ε' ψ hu hεu hn0' hcop'
    have hsx : (∑ h, twist ε' ψ D h) * (∑ h, twist ε' ψ D h) = s₂ * s₂ := by
      rw [twist_sum_sq_of_isSDS hD ε' ψ hu hεu, hs₂, hn]
    obtain ⟨e, he, σ, hσ, hxv⟩ := exists_entry (H := ZMod v) hx hdx hmx (hb₁ t htH' ht') hsx
    exact ⟨e, he, b₁, σ, hσ, hxv⟩
  obtain ⟨dv, hdv1, hdv0⟩ := hpp 1 0
  obtain ⟨u₁, hu₁e, hu₁⟩ := pre 0 dv
  obtain ⟨u₂, hu₂e, hu₂⟩ := pre 1 0
  have hψ₁ : ψ u₁ = 0 := by simp [hψdef, hu₁, hdv0]
  have hψ₂ : ψ u₂ = 0 := by simp [hψdef, hu₂]
  have hε₁u₁ : ε₁ u₁ = 1 := by simp [hε₁def, hu₁, hdv1]
  have hε₃u₁ : (ε₁ + ε) u₁ = 1 := by
    rw [AddMonoidHom.add_apply, hε₁u₁, hu₁e, add_zero]
  obtain ⟨e₁, he₁, b₁, σ₁, hσ₁, hr₁⟩ := chan ε₁ u₁ hψ₁ hε₁u₁
  obtain ⟨e₂, he₂, b₂, σ₂, hσ₂, hr₂⟩ := chan ε u₂ hψ₂ hu₂e
  obtain ⟨e₃, he₃, b₃, σ₃, hσ₃, hr₃⟩ := chan (ε₁ + ε) u₁ hψ₁ hε₃u₁
  -- the order-4 level
  obtain ⟨f₁, d₁, hd₁, hdv₁⟩ := hlist φ₁ hφ₁
  obtain ⟨f₂, d₂, hd₂, hdv₂⟩ := hlist φ₂ hφ₂
  -- alignment
  obtain ⟨y₀, -, hy₀⟩ := hpp 0 b₀
  have h01 : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
  have hb1 : bitSign 1 = -1 := by decide
  have hb0 : bitSign 0 = 1 := by decide
  have hτ₀ : bitSign (par y₀) = 1 ∨ bitSign (par y₀) = -1 := by
    rcases h01 (par y₀) with h | h <;> rw [h]
    · exact Or.inl hb0
    · exact Or.inr hb1
  set τ₀ := bitSign (par y₀) with hτ₀def
  set t₀ : ZMod M := if σ₀ = 1 then 0 else s with ht₀
  have hanti : ∀ (F : ZMod M → ℤ) (Y : ZMod M),
      ChannelPowSearch.delta F s (Y + t₀) = σ₀ * ChannelPowSearch.delta F s Y := by
    intro F Y
    rcases hσ₀ with h | h
    · simp [ht₀, h]
    · have : t₀ = s := by simp [ht₀, h]
      rw [this, delta_add_self hss, h]; ring
  have hsg : ∀ σ σ' : ℤ, (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) →
      σ * σ' = 1 ∨ σ * σ' = -1 := by
    rintro σ σ' (rfl | rfl) (rfl | rfl) <;> norm_num
  have hστ := hsg _ _ hσ₀ hτ₀
  have mem (e : List ℕ) (he : e ∈ L1) (b : ZMod v) (σ τ : ℤ) (hσ : σ = 1 ∨ σ = -1)
      (hτ : τ = 1 ∨ τ = -1) :
      transl (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v))
        (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e)
        (Indexed.equiv (b₀ - b)) (τ * σ) ∈ A :=
    hA ▸ transl_mem_cands (hv1 ▸ List.mem_map_of_mem he) (Indexed.equiv _).isLt (hsg _ _ hτ hσ)
  set E₀ := vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e₀ with hE₀def
  set a₁ := transl (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v))
    (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e₁)
    (Indexed.equiv (b₀ - b₁)) ((σ₀ * τ₀) * σ₁) with ha₁
  set a₂ := transl (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v))
    (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e₂)
    (Indexed.equiv (b₀ - b₂)) (σ₀ * σ₂) with ha₂
  set a₃ := transl (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v))
    (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c) e₃)
    (Indexed.equiv (b₀ - b₃)) ((σ₀ * τ₀) * σ₃) with ha₃
  set B : ℕ := 2 * (2 * c) with hB
  set C₁ := (d₁.rotate (y₀ + t₀ - f₁).val).map fun a : ℕ => (a : ℤ) - B with hC₁
  set C₂ := (d₂.rotate (y₀ + t₀ - f₂).val).map fun a : ℕ => (a : ℤ) - B with hC₂
  have hl₁ : C₁.length = M := by rw [hC₁, List.length_map, List.length_rotate, hLD d₁ hd₁]
  have hl₂ : C₂.length = M := by rw [hC₂, List.length_map, List.length_rotate, hLD d₂ hd₂]
  have hCv : ∀ (F : ZMod M → ℤ) (d : List ℕ) (f : ZMod M), d.length = M →
      (∀ x < M, ((d.getD x 0 : ℕ) : ℤ) =
        (B : ℤ) + ChannelPowSearch.delta F s ((x : ZMod M) + f)) →
      ∀ y < M, ((d.rotate (y₀ + t₀ - f).val).map fun a : ℕ => (a : ℤ) - B).getD y 0 =
        σ₀ * ChannelPowSearch.delta F s ((y : ZMod M) + y₀) := by
    intro F d f hdl hd y hy
    rw [getD_rot hdl hy, hd _ (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne M))), ← hanti,
      add_sub_cancel_left]
    congr 1
    rw [ZMod.natCast_mod]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hC₁m : C₁ ∈ CC := hCC ▸ rot_mem_rots hd₁ (ZMod.val_lt _)
  have hC₂m : C₂ ∈ CC := hCC ▸ rot_mem_rots hd₂ (ZMod.val_lt _)
  -- Klein's level at every point of `V`
  have hkl : kl (2 * (c : ℤ)) v E₀ a₁ a₂ a₃ = true := by
    simp only [kl, List.all_eq_true, List.mem_range]
    intro z hz
    obtain ⟨x, rfl⟩ := exists_equiv_eq (H := ZMod v) hz
    rw [hE₀def, ha₁, ha₂, ha₃, getD_vecOf (Indexed.equiv x).isLt, hv₀, transl_val hσ₁ hr₁,
      transl_val hσ₂ hr₂, transl_val hσ₃ hr₃]
    have hk := fullPt_channels ε₁ ε ψ D hΦK hcardK (x + b₀)
    push_cast at hk
    rcases hτ₀ with h | h
    · rw [h, mul_one, fullPt_sign hσ₀]; exact hk
    · rw [h, show σ₀ * -1 * twist ε₁ ψ D (x + b₀) = -(σ₀ * twist ε₁ ψ D (x + b₀)) by ring,
        show σ₀ * -1 * twist (ε₁ + ε) ψ D (x + b₀) = -(σ₀ * twist (ε₁ + ε) ψ D (x + b₀)) by ring,
        fullPt_flip, fullPt_sign hσ₀]
      exact hk
  -- the order-8 level at every point of `ZMod M`
  have hfv : fV (c : ℤ) (mix v M E₀ a₁) (mix v M a₂ a₃) C₁ C₂ = true := by
    refine all4_of _ _ _ _ (by rw [length_mix, length_mix]) (by rw [length_mix, hl₁])
      (by rw [length_mix, hl₂]) fun y hy => ?_
    rw [length_mix] at hy
    have hYv : (y : ZMod M).val = y := ZMod.val_cast_of_lt hy
    have hr : y % v = (Indexed.equiv (π (y : ZMod M)) : ℕ) := by
      change y % v = (π (y : ZMod M)).val
      rw [hπv, hYv]
    have hlt : (Indexed.equiv (π (y : ZMod M)) : ℕ) < Indexed.size (ZMod v) :=
      (Indexed.equiv _).isLt
    rw [getD_mix hy, getD_mix hy, hr, hE₀def, ha₁, ha₂, ha₃, getD_vecOf hlt, hv₀,
      transl_val hσ₁ hr₁, transl_val hσ₂ hr₂, transl_val hσ₃ hr₃,
      hCv _ d₁ f₁ (hLD d₁ hd₁) hdv₁ y hy,
      hCv _ d₂ f₂ (hLD d₂ hd₂) hdv₂ y hy]
    set Y := (y : ZMod M) + y₀ with hY
    have hπY : π (y : ZMod M) + b₀ = π Y := by rw [hY, map_add, hy₀]
    have hsgY : sgY y * τ₀ = bitSign (par Y) := by
      rw [hY, map_add, bitSign_add, hpar (y : ZMod M), hYv]
    rw [hπY]
    have e1 : ∀ X R : ℤ, σ₀ * X + sgY y * (σ₀ * τ₀ * R) = σ₀ * (X + bitSign (par Y) * R) :=
      fun X R => by rw [← hsgY]; ring
    rw [e1, e1, fullZ_sign hσ₀]
    have h0 := comboZ_eq π par j hK hs0 hss hj1 φ₁ ε D Y 0
    have h1 := comboZ_eq π par j hK hs0 hss hj1 φ₁ ε D Y 1
    rw [← hψdef, ← hε₁def, ← hφ₂def] at h0 h1
    have hb (b : ZMod 2) := abs_le.1 (abs_contract_le (ε.prod φ₁) D (b, Y))
    simp only [card_fibre_eq hΦ hcardΦ] at hb
    have w0 := hb 0
    have w1 := hb 1
    rw [bitSign_add, hb1] at h1
    rw [add_zero, hb0] at h0
    rcases (show bitSign (par Y) = 1 ∨ bitSign (par Y) = -1 by
      rcases h01 (par Y) with h | h <;> rw [h]
      · exact Or.inl hb0
      · exact Or.inr hb1) with h | h <;>
    · rw [h] at h0 h1 ⊢
      simp only [fullZ, decide_eq_true_eq]
      omega
  exact false_of_joinZ (hj E₀ (hv0 ▸ List.mem_map_of_mem he₀)) (mem e₁ he₁ b₁ σ₁ (σ₀ * τ₀) hσ₁ hστ)
    (mem e₂ he₂ b₂ σ₂ σ₀ hσ₂ hσ₀) (mem e₃ he₃ b₃ σ₃ (σ₀ * τ₀) hσ₃ hστ) hC₁m hC₂m hl₁ hl₂ hkl hfv

open KleinJoin CosetSearch KleinTomography Klein3 in
/-- **No SDS when the order-8 join on `Z4 × Z2 × V` is empty, halved lists.** As
`false_of_z4z2`, with `v` odd, `2` self-conjugate on `ZMod v` and `k − λ = 4n'`: the order-4
lists `LD` hold `2c + Δ / 2` (`CertLOK` with bound `2c` and `n'`); the join runs on `dbl LD`. -/
theorem false_of_z4z2_half (hD : IsSDS k lam D) {v M : ℕ} [NeZero v] [NeZero M]
    (hM : M = 4 * v) (hv2 : v % 2 = 1) {i : ℕ} (hi : 0 < i) (hsc : ∀ x : ZMod v, 2 ^ i • x = -x)
    (φ₁ : G →+ ZMod M) (ε : G →+ ZMod 2) (hΦ : Function.Surjective (ε.prod φ₁)) {c : ℕ}
    (hcard : Fintype.card G = c * (2 * M))
    (π : ZMod M →+ ZMod v) (par : ZMod M →+ ZMod 2) (j : ZMod 2 →+ ZMod M)
    (hK : ∀ d, π d = 0 ∧ par d = 0 ↔ d = 0 ∨ d = ((2 * v : ℕ) : ZMod M))
    (hs0 : ((2 * v : ℕ) : ZMod M) ≠ 0) (hj1 : j 1 = ((2 * v : ℕ) : ZMod M))
    (hpar : ∀ y : ZMod M, bitSign (par y) = sgY y.val)
    (hπv : ∀ y : ZMod M, (π y).val = y.val % v)
    (hpp : ∀ e z, ∃ y, par y = e ∧ π y = z)
    {n n' : ℕ} (hn : (n : ℤ) = k - lam) (hn' : (k : ℤ) - lam = 4 * n') (hn0 : 0 < n)
    (hlam : 0 ≤ lam) (hcop : Nat.Coprime v n)
    {t : ℕ} (htH : Nat.Coprime t v)
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, ∀ x : ZMod v, t • x = p ^ f • x) {s₀ s₂ : ℤ}
    (hs : s₀ * s₀ = k + lam * (((8 * c : ℕ) : ℤ) * Fintype.card (ZMod v) - 1))
    (hs₂ : s₂ * s₂ = n) {L0 L1 : List (List ℕ)}
    (hc : cosetListCheck (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) (8 * c) k lam t s₀ L0 =
      true)
    (hx : cosetListCheck (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) (8 * c) n 0 t s₂ L1 =
      true)
    {VL0 VL1 A : List (List ℤ)}
    (hv0 : L0.map (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c)) = VL0)
    (hv1 : L1.map (vecOf (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) t (8 * c)) = VL1)
    (hA : cands (Indexed.size (ZMod v)) (Indexed.addIdx (ZMod v)) VL1 = A)
    {T₁ L₁ T₂ L₂ u : ℕ} {R₁ : List (ℕ × Bool)} {certs : List Cert} {LD : List (List ℕ)}
    (hch : ChanList M k lam 2 1 v (2 * v) T₁ L₁ T₂ L₂ u R₁ certs)
    (hcert : ∀ ct ∈ certs, CertLOK M (2 * c) n' (2 * v) T₁ T₂ (2 == 2) LD ct)
    {CC : List (List ℤ)} (hCC : rots M (2 * (2 * c)) (dbl LD) = CC)
    (hLD : ∀ d ∈ LD, d.length = M)
    {BkR BkC BkD : List (ℕ × List (List ℤ))}
    (hj : ∀ E₀ ∈ VL0, joinZ c v M E₀ A CC BkR BkC BkD = true) : False := by
  have hcM : Fintype.card G = (2 * c) * M := by rw [hcard]; ring
  refine false_of_z4z2_of_listed hD hM φ₁ ε hΦ hcard π par j hK hs0 hj1 hpar hπv hpp hn hn0 hlam
    hcop htH ht hs hs₂ hc hx hv0 hv1 hA (fun φ hφ => ?_) hCC (length_dbl hLD) hj
  have h4 : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam := ⟨n', by rw [hn']; ring⟩
  obtain ⟨e, d, hd, hdv⟩ := hD.exists_listed_half φ hφ hcM hn'
    (hD.even_delta hM hv2 φ hφ hcM hi hsc h4) hch hcert
  refine ⟨e, d.map (2 * ·), List.mem_map_of_mem hd, fun x hx => ?_⟩
  rw [getD_dbl]
  have := hdv x hx
  push_cast at this ⊢
  linarith

open KleinJoin CosetSearch KleinTomography Klein3 in
/-- `not_hasSDS_of_z4z2Row` with halved lists (`false_of_z4z2_half`): also `v` odd,
`v ∣ 2^i + 1` and `k − λ = 4n'`; the order-4 certificates search `Δ / 2` (bound `2c`, `n'`) and
the join runs on the rotations of `dbl LD`. -/
theorem not_hasSDS_of_z4z2RowHalf {ms A₁ a₂ us₁ us₂ : List ℕ} {v M c k n n' t i : ℕ}
    {lam s₀ s₂ : ℤ}
    (hM : M = 4 * v) (hv : 0 < v) (hdv : v ∣ M) (h2 : 2 ∣ M) (hjM : M ∣ 2 * v * 2)
    (hF₁ : FormOk M A₁ ms) (hF₂ : FormOk 2 a₂ ms)
    (hu₁ : form M A₁ ms hF₁ (Grp.ofList ms us₁) = 1)
    (hu₁' : form 2 a₂ ms hF₂ (Grp.ofList ms us₁) = 0)
    (hu₂ : form M A₁ ms hF₁ (Grp.ofList ms us₂) = 0)
    (hu₂' : form 2 a₂ ms hF₂ (Grp.ofList ms us₂) = 1)
    (hprod : ms.prod = c * (2 * M))
    (hK : ∀ d : ZMod M, ((ZMod.castHom hdv (ZMod v)) d = 0 ∧ (ZMod.castHom h2 (ZMod 2)) d = 0) ↔
      d = 0 ∨ d = ((2 * v : ℕ) : ZMod M))
    (hs0 : ((2 * v : ℕ) : ZMod M) ≠ 0)
    (hj1 : zmodMul 2 M (2 * v) hjM 1 = ((2 * v : ℕ) : ZMod M))
    (hpar : ∀ y : ZMod M, bitSign ((ZMod.castHom h2 (ZMod 2)) y) = sgY y.val)
    (hπv : ∀ y : ZMod M, ((ZMod.castHom hdv (ZMod v)) y).val = y.val % v)
    (hpp : ∀ e : ZMod 2, ∀ z : ZMod v,
      ∃ y : ZMod M, (ZMod.castHom h2 (ZMod 2)) y = e ∧ (ZMod.castHom hdv (ZMod v)) y = z)
    (hn : (n : ℤ) = k - lam) (hn0 : 0 < n) (hlam : 0 ≤ lam) (hcop : Nat.Coprime v n)
    (htH : Nat.Coprime t v)
    (hpf : ∀ p ∈ List.range (n + 1), n % p = 0 → IsPrimeTD p →
      ∃ f ∈ List.range v, t % v = p ^ f % v)
    (hs : s₀ * s₀ = k + lam * ((ms.prod : ℤ) - 1)) (hs₂ : s₂ * s₂ = n)
    (hv2 : v % 2 = 1) (hi : 0 < i) (hvi : (2 ^ i + 1) % v = 0) (hn' : n = 4 * n')
    {L0 L1 : List (List ℕ)} {VL0 VL1 A : List (List ℤ)}
    (hc : onGrp [v] (fun v add => cosetListCheck v add (8 * c) k lam t s₀ L0) = true)
    (hx : onGrp [v] (fun v add => cosetListCheck v add (8 * c) n 0 t s₂ L1) = true)
    (hv0 : onGrp [v] (fun v add => decide (L0.map (vecOf v add t (8 * c)) = VL0)) = true)
    (hv1 : onGrp [v] (fun v add => decide (L1.map (vecOf v add t (8 * c)) = VL1)) = true)
    (hA : onGrp [v] (fun v add => decide (cands v add VL1 = A)) = true)
    {T₁ L₁ T₂ L₂ u : ℕ} {R₁ : List (ℕ × Bool)} {certs : List Cert} {LD : List (List ℕ)}
    (hch : ChanList M k lam 2 1 v (2 * v) T₁ L₁ T₂ L₂ u R₁ certs)
    (hcert : ∀ ct ∈ certs, CertLOK M (2 * c) n' (2 * v) T₁ T₂ (2 == 2) LD ct)
    {CC : List (List ℤ)} (hCC : rots M (2 * (2 * c)) (dbl LD) = CC)
    (hLD : ∀ d ∈ LD, d.length = M)
    {BkR BkC BkD : List (ℕ × List (List ℤ))}
    (hj : ∀ E₀ ∈ VL0, joinZ c v M E₀ A CC BkR BkC BkD = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  have : NeZero v := ⟨hv.ne'⟩
  have : NeZero M := ⟨by omega⟩
  obtain ⟨hds, hc⟩ := onGrp_spec hc
  obtain ⟨hds1, hx⟩ := onGrp_spec hx
  obtain ⟨hds2, hv0⟩ := onGrp_spec hv0
  obtain ⟨hds3, hv1⟩ := onGrp_spec hv1
  obtain ⟨hds4, hA⟩ := onGrp_spec hA
  have hΦ : Function.Surjective ((form 2 a₂ ms hF₂).prod (form M A₁ ms hF₁)) := by
    rintro ⟨e, y⟩
    refine ⟨y.val • Grp.ofList ms us₁ + e.val • Grp.ofList ms us₂, ?_⟩
    rw [map_add, map_nsmul, map_nsmul, AddMonoidHom.prod_apply, AddMonoidHom.prod_apply, hu₁,
      hu₁', hu₂, hu₂', Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_zero,
      add_zero, zero_add, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hcard : Fintype.card (Grp ms) = c * (2 * M) := by rw [Grp.card_eq, hprod]
  refine false_of_z4z2_half hD hM hv2 hi (selfConj_of_mod hvi) (form M A₁ ms hF₁)
    (form 2 a₂ ms hF₂) hΦ hcard
    (ZMod.castHom hdv (ZMod v)).toAddMonoidHom (ZMod.castHom h2 (ZMod 2)).toAddMonoidHom
    (zmodMul 2 M (2 * v) hjM) hK hs0 hj1 hpar hπv hpp hn (by rw [← hn, hn']; push_cast; ring)
    hn0 hlam hcop htH (fun p hp hpn => ?_) (by rw [hs, hprod, ZMod.card, hM]; push_cast; ring) hs₂
    hc hx (of_decide_eq_true hv0) (of_decide_eq_true hv1) (of_decide_eq_true hA) hch hcert hCC hLD
    hj
  obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn)))
    (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
  exact ⟨f, zmod_nsmul_eq_of_mod hf⟩

end SignedDifferenceSets
