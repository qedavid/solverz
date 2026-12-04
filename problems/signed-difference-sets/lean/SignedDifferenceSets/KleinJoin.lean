module

public import SignedDifferenceSets.ChannelJoin

/-!
# The real level on a `C₂ × C₂ × V` quotient (G2's real-level join, R74, R80)

`ψ : G →+ H` with fibres of size `4c` and two characters `ε₁, ε₂ : G →+ ZMod 2`, independent on
`ker ψ`. The contraction `X₀` and the twists `X₁, X₂, X₃` (by `ε₁`, `ε₂`, `ε₁ + ε₂`) give the
coset sums of `Φ = (ε₁, ε₂, ψ)`: `X₀ ± X₁ ± X₂ ± X₃ = 4 · contract Φ D` (an even number of minus
signs, `combo_eq`), so each combination is `≡ 0 (mod 4)` and at most `4c` in size (`fullPt`,
`fullPt_channels`). C10 and Tan's Thm 3.4 for `u = 2` (`exists_translate_fixed_twist`) put a
translate of each, up to sign, in the lists the coset search returns (`cosetListCheck`). When no
entry of the contraction's list and signed translates of three channel entries meet `fullPt` at
every point (`kleinJoinV`, pruned by the pairs it implies, `pair_of_full`), there is no SDS
(`false_of_kleinJoin`; rows `not_hasSDS_of_kleinJoinRow`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace KleinJoin

open CosetSearch OrbitSearch KleinTomography

/-! ### Points -/

/-- The four combinations `a ± b ± c ± d` (even number of minus signs) are `≡ 0 (mod 4)` and in
`[−4C, 4C]`. -/
def fullPt (C a b c d : ℤ) : Bool :=
  decide ((a + b + c + d) % 4 = 0 ∧ (a + b - c - d) % 4 = 0 ∧ (a - b + c - d) % 4 = 0 ∧
    (a - b - c + d) % 4 = 0 ∧ -(4 * C) ≤ a + b + c + d ∧ a + b + c + d ≤ 4 * C ∧
    -(4 * C) ≤ a + b - c - d ∧ a + b - c - d ≤ 4 * C ∧ -(4 * C) ≤ a - b + c - d ∧
    a - b + c - d ≤ 4 * C ∧ -(4 * C) ≤ a - b - c + d ∧ a - b - c + d ≤ 4 * C)

/-- What `fullPt` implies for two of the four values: `a ≡ b (mod 2)`, `|a ± b| ≤ 4C`. -/
def pairPt (C a b : ℤ) : Bool :=
  decide ((a - b) % 2 = 0 ∧ -(4 * C) ≤ a + b ∧ a + b ≤ 4 * C ∧ -(4 * C) ≤ a - b ∧
    a - b ≤ 4 * C)

theorem pair_of_full {C a b c d : ℤ} (h : fullPt C a b c d = true) :
    pairPt C a b = true ∧ pairPt C a c = true ∧ pairPt C a d = true ∧ pairPt C b c = true ∧
      pairPt C b d = true ∧ pairPt C c d = true := by
  simp only [fullPt, pairPt, decide_eq_true_eq] at h ⊢
  omega

theorem fullPt_neg (C a b c d : ℤ) : fullPt C (-a) (-b) (-c) (-d) = fullPt C a b c d := by
  simp only [fullPt]
  exact decide_eq_decide.2 (by omega)

theorem fullPt_sign {C a b c d σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    fullPt C (σ * a) (σ * b) (σ * c) (σ * d) = fullPt C a b c d := by
  rcases hσ with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_one_mul, fullPt_neg]

/-! ### Vectors -/

/-- `f` holds at every position of two lists. -/
def all2 (f : ℤ → ℤ → Bool) : List ℤ → List ℤ → Bool
  | a :: as, b :: bs => f a b && all2 f as bs
  | _, _ => true

/-- `f` holds at every position of four lists. -/
def all4 (f : ℤ → ℤ → ℤ → ℤ → Bool) : List ℤ → List ℤ → List ℤ → List ℤ → Bool
  | a :: as, b :: bs, c :: cs, d :: ds => f a b c d && all4 f as bs cs ds
  | _, _, _, _ => true

theorem all2_of {f : ℤ → ℤ → Bool} :
    ∀ (as bs : List ℤ), as.length = bs.length →
      (∀ i < as.length, f (as.getD i 0) (bs.getD i 0) = true) → all2 f as bs = true
  | [], _, _, _ => by simp [all2]
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, h, hf => by
    simp only [all2, Bool.and_eq_true]
    refine ⟨by simpa using hf 0 (by simp), all2_of as bs (by simpa using h) fun i hi => ?_⟩
    simpa using hf (i + 1) (by simpa using hi)

theorem all4_of {f : ℤ → ℤ → ℤ → ℤ → Bool} :
    ∀ (as bs cs ds : List ℤ), as.length = bs.length → as.length = cs.length →
      as.length = ds.length →
      (∀ i < as.length, f (as.getD i 0) (bs.getD i 0) (cs.getD i 0) (ds.getD i 0) = true) →
        all4 f as bs cs ds = true
  | [], _, _, _, _, _, _, _ => by simp [all4]
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by simp at h
  | a :: as, b :: bs, c :: cs, d :: ds, h1, h2, h3, hf => by
    simp only [all4, Bool.and_eq_true]
    refine ⟨by simpa using hf 0 (by simp),
      all4_of as bs cs ds (by simpa using h1) (by simpa using h2) (by simpa using h3)
        fun i hi => ?_⟩
    simpa using hf (i + 1) (by simpa using hi)

/-- The translate of `E` by `γ` on `0, …, v − 1`, times `τ`. -/
def transl (v : ℕ) (add : ℕ → ℕ → ℕ) (E : List ℤ) (γ : ℕ) (τ : ℤ) : List ℤ :=
  (List.range v).map fun y => τ * E.getD (add y γ) 0

theorem length_transl (v : ℕ) (add : ℕ → ℕ → ℕ) (E : List ℤ) (γ : ℕ) (τ : ℤ) :
    (transl v add E γ τ).length = v := by
  simp [transl]

theorem getD_transl {v : ℕ} {add : ℕ → ℕ → ℕ} {E : List ℤ} {γ : ℕ} {τ : ℤ} {y : ℕ}
    (hy : y < v) : (transl v add E γ τ).getD y 0 = τ * E.getD (add y γ) 0 := by
  simp [transl, List.getD_eq_getElem?_getD, hy]

/-- Every signed translate of every vector of `VL`. -/
def cands (v : ℕ) (add : ℕ → ℕ → ℕ) (VL : List (List ℤ)) : List (List ℤ) :=
  VL.flatMap fun E => (List.range v).flatMap fun γ => [transl v add E γ 1, transl v add E γ (-1)]

theorem transl_mem_cands {v : ℕ} {add : ℕ → ℕ → ℕ} {VL : List (List ℤ)} {E : List ℤ}
    (hE : E ∈ VL) {γ : ℕ} (hγ : γ < v) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) :
    transl v add E γ τ ∈ cands v add VL := by
  simp only [cands, List.mem_flatMap, List.mem_range]
  refine ⟨E, hE, γ, hγ, ?_⟩
  rcases hτ with rfl | rfl <;> simp

/-- The join with the candidates `A` of one contraction vector `E₀`. -/
def joinA (C : ℤ) (E₀ : List ℤ) (A : List (List ℤ)) : Bool :=
  A.all fun a₁ => A.all fun a₂ => !all2 (pairPt C) a₁ a₂ ||
    A.all fun a₃ => !(all2 (pairPt C) a₁ a₃ && all2 (pairPt C) a₂ a₃ &&
      all4 (fullPt C) E₀ a₁ a₂ a₃)

/-- No vector `E₀` of `VL0` and signed translates of three vectors of `VL1` meet `fullPt` at every
point. -/
def kleinJoinV (v : ℕ) (add : ℕ → ℕ → ℕ) (C : ℤ) (VL0 VL1 : List (List ℤ)) : Bool :=
  VL0.all fun E₀ => joinA C E₀ ((cands v add VL1).filter (all2 (pairPt C) E₀))

/-- `kleinJoinV` is sound: no choice meets `fullPt` at every point. -/
theorem false_of_kleinJoinV {v : ℕ} {add : ℕ → ℕ → ℕ} {C : ℤ} {VL0 VL1 : List (List ℤ)}
    (hj : kleinJoinV v add C VL0 VL1 = true) {E₀ E₁ E₂ E₃ : List ℤ} (h₀ : E₀ ∈ VL0)
    (hl₀ : E₀.length = v) (h₁ : E₁ ∈ VL1) (h₂ : E₂ ∈ VL1) (h₃ : E₃ ∈ VL1) {γ₁ γ₂ γ₃ : ℕ}
    (hγ₁ : γ₁ < v) (hγ₂ : γ₂ < v) (hγ₃ : γ₃ < v) {τ₁ τ₂ τ₃ : ℤ} (hτ₁ : τ₁ = 1 ∨ τ₁ = -1)
    (hτ₂ : τ₂ = 1 ∨ τ₂ = -1) (hτ₃ : τ₃ = 1 ∨ τ₃ = -1)
    (hf : ∀ y < v, fullPt C (E₀.getD y 0) (τ₁ * E₁.getD (add y γ₁) 0)
      (τ₂ * E₂.getD (add y γ₂) 0) (τ₃ * E₃.getD (add y γ₃) 0) = true) : False := by
  set a₁ := transl v add E₁ γ₁ τ₁
  set a₂ := transl v add E₂ γ₂ τ₂
  set a₃ := transl v add E₃ γ₃ τ₃
  have hf' : ∀ y < v, fullPt C (E₀.getD y 0) (a₁.getD y 0) (a₂.getD y 0) (a₃.getD y 0) = true :=
    fun y hy => by rw [getD_transl hy, getD_transl hy, getD_transl hy]; exact hf y hy
  have hp := fun y hy => pair_of_full (hf' y hy)
  have l₁ := length_transl v add E₁ γ₁ τ₁
  have l₂ := length_transl v add E₂ γ₂ τ₂
  have l₃ := length_transl v add E₃ γ₃ τ₃
  have hA (a : List ℤ) (ha : a ∈ cands v add VL1) (hl : a.length = v)
      (hpa : ∀ y < v, pairPt C (E₀.getD y 0) (a.getD y 0) = true) :
      a ∈ (cands v add VL1).filter (all2 (pairPt C) E₀) :=
    List.mem_filter.2 ⟨ha, all2_of _ _ (by rw [hl₀, hl]) fun i hi => hpa i (hl₀ ▸ hi)⟩
  have m₁ := hA a₁ (transl_mem_cands h₁ hγ₁ hτ₁) l₁ fun y hy => (hp y hy).1
  have m₂ := hA a₂ (transl_mem_cands h₂ hγ₂ hτ₂) l₂ fun y hy => (hp y hy).2.1
  have m₃ := hA a₃ (transl_mem_cands h₃ hγ₃ hτ₃) l₃ fun y hy => (hp y hy).2.2.1
  have p₁₂ : all2 (pairPt C) a₁ a₂ = true :=
    all2_of _ _ (by rw [l₁, l₂]) fun i hi => (hp i (l₁ ▸ hi)).2.2.2.1
  have p₁₃ : all2 (pairPt C) a₁ a₃ = true :=
    all2_of _ _ (by rw [l₁, l₃]) fun i hi => (hp i (l₁ ▸ hi)).2.2.2.2.1
  have p₂₃ : all2 (pairPt C) a₂ a₃ = true :=
    all2_of _ _ (by rw [l₂, l₃]) fun i hi => (hp i (l₂ ▸ hi)).2.2.2.2.2
  have f₄ : all4 (fullPt C) E₀ a₁ a₂ a₃ = true :=
    all4_of _ _ _ _ (by rw [hl₀, l₁]) (by rw [hl₀, l₂]) (by rw [hl₀, l₃])
      fun i hi => hf' i (hl₀ ▸ hi)
  simp only [kleinJoinV, joinA, List.all_eq_true] at hj
  have := hj E₀ h₀ a₁ m₁ a₂ m₂
  rw [p₁₂, Bool.not_true, Bool.false_or, List.all_eq_true] at this
  have h3 := this a₃ m₃
  rw [p₁₃, p₂₃, f₄] at h3
  exact absurd h3 (by decide)

/-! ### The coset sums of `Φ = (ε₁, ε₂, ψ)` -/

section Group

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H]

theorem weight_eq (e₁ e₂ a b : ZMod 2) :
    1 + bitSign e₁ * bitSign a + bitSign e₂ * bitSign b + bitSign (e₁ + e₂) * bitSign (a + b) =
      if a = e₁ ∧ b = e₂ then 4 else 0 := by
  revert e₁ e₂ a b
  decide

omit [Fintype H] in
/-- `X₀ + (−1)^{e₁} X₁ + (−1)^{e₂} X₂ + (−1)^{e₁ + e₂} X₃ = 4 · contract Φ D (e₁, e₂, z)`. -/
theorem combo_eq (ε₁ ε₂ : G →+ ZMod 2) (ψ : G →+ H) (D : G → SignType) (z : H)
    (e₁ e₂ : ZMod 2) :
    contract ψ D z + bitSign e₁ * twist ε₁ ψ D z + bitSign e₂ * twist ε₂ ψ D z +
        bitSign (e₁ + e₂) * twist (ε₁ + ε₂) ψ D z =
      4 * contract (ε₁.prod (ε₂.prod ψ)) D (e₁, e₂, z) := by
  classical
  have e : contract ψ D z + bitSign e₁ * twist ε₁ ψ D z + bitSign e₂ * twist ε₂ ψ D z +
      bitSign (e₁ + e₂) * twist (ε₁ + ε₂) ψ D z =
      ∑ x ∈ fibre ψ z, (1 + bitSign e₁ * bitSign (ε₁ x) + bitSign e₂ * bitSign (ε₂ x) +
        bitSign (e₁ + e₂) * bitSign (ε₁ x + ε₂ x)) * (D x : ℤ) := by
    simp only [twist, contract, fibre, AddMonoidHom.add_apply, Finset.mul_sum, add_mul, one_mul,
      Finset.sum_add_distrib, mul_assoc]
  rw [e]
  simp only [weight_eq, ite_mul, zero_mul]
  rw [← Finset.sum_filter, contract, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun x _ => rfl
  ext x
  simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.prod_apply,
    Prod.mk.injEq]
  tauto

/-- At every point the contraction and the three twists meet `fullPt` with `C = c`, the size of
`Φ`'s fibres. -/
theorem fullPt_channels (ε₁ ε₂ : G →+ ZMod 2) (ψ : G →+ H) (D : G → SignType) {c : ℕ}
    (hΦ : Function.Surjective (ε₁.prod (ε₂.prod ψ)))
    (hcard : Fintype.card G = c * Fintype.card (ZMod 2 × ZMod 2 × H)) (z : H) :
    fullPt c (contract ψ D z) (twist ε₁ ψ D z) (twist ε₂ ψ D z) (twist (ε₁ + ε₂) ψ D z) =
      true := by
  have hb (e₁ e₂ : ZMod 2) := abs_contract_le (ε₁.prod (ε₂.prod ψ)) D (e₁, e₂, z)
  have hc (e₁ e₂ : ZMod 2) := combo_eq ε₁ ε₂ ψ D z e₁ e₂
  simp only [card_fibre_eq hΦ hcard] at hb
  have s0 : bitSign 0 = 1 := rfl
  have s1 : bitSign 1 = -1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have c00 := hc 0 0
  have c10 := hc 1 0
  have c01 := hc 0 1
  have c11 := hc 1 1
  have b00 := abs_le.1 (hb 0 0)
  have b10 := abs_le.1 (hb 1 0)
  have b01 := abs_le.1 (hb 0 1)
  have b11 := abs_le.1 (hb 1 1)
  simp only [add_zero, zero_add, h11, s0, s1, one_mul, neg_one_mul] at c00 c10 c01 c11
  simp only [fullPt, decide_eq_true_eq]
  omega

end Group

/-! ### The join on a group -/

section Join

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
  [DecidableEq H] [Indexed H] {k : ℕ} {lam : ℤ} {D : G → SignType}

omit [DecidableEq H] in
/-- No SDS when the lists of `cosetListCheck` hold every fixed contraction (sum `s`) and every
fixed channel of order 2 (sum `s₂ = √n`) up to sign, and `kleinJoinV` on their vectors finds no
choice meeting `fullPt` (`ψ`'s fibres have `4c` elements, `ε₁`, `ε₂` independent on `ker ψ`). -/
theorem false_of_kleinJoin (hD : IsSDS k lam D) (ψ : G →+ H) (hψ : Function.Surjective ψ)
    {c : ℕ} (hcard : Fintype.card G = (4 * c) * Fintype.card H) (ε₁ ε₂ : G →+ ZMod 2)
    {u₁ u₂ : G} (hu₁ : ψ u₁ = 0) (hu₂ : ψ u₂ = 0) (h₁₁ : ε₁ u₁ = 1) (h₂₁ : ε₂ u₁ = 0)
    (h₁₂ : ε₁ u₂ = 0) (h₂₂ : ε₂ u₂ = 1) {n : ℕ} (hn : (n : ℤ) = k - lam) (hn0 : 0 < n)
    (hlam : 0 ≤ lam) (hcop : Nat.Coprime (Fintype.card H) n) {t : ℕ}
    (htH : Nat.Coprime t (Fintype.card H))
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x) {s s₂ : ℤ}
    (hs : s * s = k + lam * ((4 * c : ℕ) * Fintype.card H - 1)) (hs₂ : s₂ * s₂ = n)
    {L0 L1 : List (List ℕ)}
    (hc : cosetListCheck (Indexed.size H) (Indexed.addIdx H) (4 * c) k lam t s L0 = true)
    (hx : cosetListCheck (Indexed.size H) (Indexed.addIdx H) (4 * c) n 0 t s₂ L1 = true)
    {VL0 VL1 : List (List ℤ)}
    (hv0 : L0.map (vecOf (Indexed.size H) (Indexed.addIdx H) t (4 * c)) = VL0)
    (hv1 : L1.map (vecOf (Indexed.size H) (Indexed.addIdx H) t (4 * c)) = VL1)
    (hj : kleinJoinV (Indexed.size H) (Indexed.addIdx H) c VL0 VL1 = true) : False := by
  classical
  have hn0' : (k : ℤ) - lam ≠ 0 := by rw [← hn]; exact_mod_cast hn0.ne'
  have hcop' : IsCoprime (Fintype.card H : ℤ) ((k : ℤ) - lam) := by
    rw [← hn]; exact Nat.isCoprime_iff_coprime.2 hcop
  have ht' : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (k : ℤ) - lam → ∃ f : ℕ, ∀ x : H, t • x = p ^ f • x :=
    fun p hp hpn => ht p hp (by rw [← hn] at hpn; exact_mod_cast hpn)
  have hfib := card_fibre_eq hψ hcard
  -- the contraction
  have hda : Demands (4 * c) k lam (contract ψ D) :=
    { bound := fun h => by have := abs_contract_le ψ D h; rwa [hfib] at this
      sq := by
        have hc1 : 1 ≤ 4 * c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · have := (Fintype.card_pos : 0 < Fintype.card G)
            rw [hcard, h0] at this
            simp at this
          · omega
        rw [hD.contract_sq ψ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
      corr := fun g hg => by rw [hD.contract_autocorr ψ g hg, hfib]
      abs := hD.sum_abs_contract_le ψ
      parity := hD.sum_abs_contract_parity ψ }
  have hma : (k : ℤ) ≤ ∑ h, maxMarked ((4 * c : ℕ) : ℤ) (contract ψ D h) := by
    rw [← hD.sum_marked ψ]
    refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
    have := marked_le_card ψ D h
    rw [hfib] at this
    exact_mod_cast this
  obtain ⟨b₀, hb₀⟩ := hD.exists_translate_fixed_contract' ψ hψ hcard hn0' hcop'
  have hsa : (∑ h, contract ψ D h) * (∑ h, contract ψ D h) = s * s := by
    rw [← sq, hD.sum_contract_sq ψ hψ hcard, hs]
  obtain ⟨e₀, he₀, σ₀, hσ₀, hv₀⟩ := exists_entry hc hda hma (hb₀ t htH ht') hsa
  -- the channels
  have chan : ∀ (ε : G →+ ZMod 2) (u : G), ψ u = 0 → ε u = 1 →
      ∃ e ∈ L1, ∃ b : H, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ x : H,
        entryVal (Indexed.size H) (Indexed.addIdx H) t (4 * c) e (Indexed.equiv x) =
          σ * twist ε ψ D (x + b) := by
    intro ε u hu hεu
    have hdx : Demands (4 * c) n 0 (twist ε ψ D) := twist_demands hD ε ψ hψ hcard hu hεu hn
    have hmx := twist_le_sum_maxMarked hD ε ψ hψ hcard hn hlam
    obtain ⟨b₁, hb₁⟩ := hD.exists_translate_fixed_twist ε ψ hu hεu hn0' hcop'
    have hsx : (∑ h, twist ε ψ D h) * (∑ h, twist ε ψ D h) = s₂ * s₂ := by
      rw [twist_sum_sq_of_isSDS hD ε ψ hu hεu, hs₂, hn]
    obtain ⟨e, he, σ, hσ, hxv⟩ := exists_entry hx hdx hmx (hb₁ t htH ht') hsx
    exact ⟨e, he, b₁, σ, hσ, hxv⟩
  obtain ⟨e₁, he₁, b₁, σ₁, hσ₁, hv₁⟩ := chan ε₁ u₁ hu₁ h₁₁
  obtain ⟨e₂, he₂, b₂, σ₂, hσ₂, hv₂⟩ := chan ε₂ u₂ hu₂ h₂₂
  obtain ⟨e₃, he₃, b₃, σ₃, hσ₃, hv₃⟩ := chan (ε₁ + ε₂) u₁ hu₁ (by
    rw [AddMonoidHom.add_apply, h₁₁, h₂₁, add_zero])
  -- `Φ`
  have hΦ : Function.Surjective (ε₁.prod (ε₂.prod ψ)) := by
    rintro ⟨a, b, z⟩
    obtain ⟨g, rfl⟩ := hψ z
    refine ⟨g + (a - ε₁ g).val • u₁ + (b - ε₂ g).val • u₂, ?_⟩
    have e1 : ε₁ (g + (a - ε₁ g).val • u₁ + (b - ε₂ g).val • u₂) = a := by
      simp only [map_add, map_nsmul, h₁₁, h₁₂, smul_zero, add_zero, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val]
      ring
    have e2 : ε₂ (g + (a - ε₁ g).val • u₁ + (b - ε₂ g).val • u₂) = b := by
      simp only [map_add, map_nsmul, h₂₁, h₂₂, smul_zero, add_zero, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val]
      ring
    have e3 : ψ (g + (a - ε₁ g).val • u₁ + (b - ε₂ g).val • u₂) = ψ g := by
      simp only [map_add, map_nsmul, hu₁, hu₂, smul_zero, add_zero]
    simp only [AddMonoidHom.prod_apply, e1, e2, e3]
  have hcardΦ : Fintype.card G = c * Fintype.card (ZMod 2 × ZMod 2 × H) := by
    rw [hcard, Fintype.card_prod, Fintype.card_prod, ZMod.card]
    ring
  have hsg : ∀ σ σ' : ℤ, (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) → σ * σ' = 1 ∨ σ * σ' = -1 := by
    rintro σ σ' (rfl | rfl) (rfl | rfl) <;> norm_num
  have hcancel : ∀ σ σ' a : ℤ, (σ' = 1 ∨ σ' = -1) → σ * σ' * (σ' * a) = σ * a := by
    rintro σ σ' a (rfl | rfl) <;> ring
  have hl (e : List ℕ) : (vecOf (Indexed.size H) (Indexed.addIdx H) t (4 * c) e).length =
      Indexed.size H := by simp [vecOf]
  refine false_of_kleinJoinV hj (hv0 ▸ List.mem_map_of_mem he₀) (hl e₀)
    (hv1 ▸ List.mem_map_of_mem he₁) (hv1 ▸ List.mem_map_of_mem he₂)
    (hv1 ▸ List.mem_map_of_mem he₃) (Indexed.equiv (b₀ - b₁)).isLt
    (Indexed.equiv (b₀ - b₂)).isLt (Indexed.equiv (b₀ - b₃)).isLt (hsg σ₀ σ₁ hσ₀ hσ₁)
    (hsg σ₀ σ₂ hσ₀ hσ₂) (hsg σ₀ σ₃ hσ₀ hσ₃) fun y hy => ?_
  obtain ⟨x, rfl⟩ := exists_equiv_eq hy
  rw [getD_vecOf hy, getD_vecOf (addIdx_lt hy (Indexed.equiv _).isLt),
    getD_vecOf (addIdx_lt hy (Indexed.equiv _).isLt),
    getD_vecOf (addIdx_lt hy (Indexed.equiv _).isLt), ← Indexed.equiv_add, ← Indexed.equiv_add,
    ← Indexed.equiv_add, hv₀, hv₁, hv₂, hv₃, hcancel _ _ _ hσ₁, hcancel _ _ _ hσ₂,
    hcancel _ _ _ hσ₃, show x + (b₀ - b₁) + b₁ = x + b₀ by abel,
    show x + (b₀ - b₂) + b₂ = x + b₀ by abel, show x + (b₀ - b₃) + b₃ = x + b₀ by abel,
    fullPt_sign hσ₀]
  exact fullPt_channels ε₁ ε₂ ψ D hΦ hcardΦ (x + b₀)

end Join

end KleinJoin

open KleinJoin CosetSearch

/-- The join, one contraction vector at a time (one declaration each). -/
theorem onGrp_kleinJoinV_cons {ds : List ℕ} {C : ℤ} {a : List ℤ} {l VL1 : List (List ℤ)}
    (h1 : onGrp ds (fun v add => kleinJoinV v add C [a] VL1) = true)
    (h2 : onGrp ds (fun v add => kleinJoinV v add C l VL1) = true) :
    onGrp ds (fun v add => kleinJoinV v add C (a :: l) VL1) = true := by
  obtain ⟨hds, h1⟩ := onGrp_spec h1
  obtain ⟨hds₂, h2⟩ := onGrp_spec h2
  simp only [onGrp, dite_eq_left hds]
  simp only [kleinJoinV, List.all_cons, List.all_nil, Bool.and_true] at h1 h2 ⊢
  rw [h1, h2, Bool.and_self]

theorem onGrp_kleinJoinV_cons_of {ds : List ℕ} {C : ℤ} {a : List ℤ} {A : List (List ℤ)}
    {l VL1 : List (List ℤ)}
    (hA : onGrp ds (fun v add => decide ((cands v add VL1).filter (all2 (pairPt C) a) = A)) =
      true)
    (hj : joinA C a A = true)
    (h2 : onGrp ds (fun v add => kleinJoinV v add C l VL1) = true) :
    onGrp ds (fun v add => kleinJoinV v add C (a :: l) VL1) = true := by
  obtain ⟨hds, hA⟩ := onGrp_spec hA
  obtain ⟨hds₂, h2⟩ := onGrp_spec h2
  simp only [onGrp, dite_eq_left hds]
  simp only [kleinJoinV, List.all_cons, of_decide_eq_true hA, hj, Bool.true_and] at h2 ⊢
  exact h2

theorem onGrp_kleinJoinV_nil {ds : List ℕ} {C : ℤ} {VL1 : List (List ℤ)}
    (hds : ∀ d ∈ ds, 0 < d) : onGrp ds (fun v add => kleinJoinV v add C [] VL1) = true := by
  simp only [onGrp, dite_eq_left hds, kleinJoinV, List.all_nil]

/-! ### The join by residues mod 4

`fullPt` forces `a₃ ≡ −(E₀ + a₁ + a₂) (mod 4)` at every point, so the third candidate is looked
up in buckets of `A` by residue vector (`joinB`); `bucketsOK` checks that every element of `A` is
in the bucket of its residues, and then `joinB` gives `joinA` (`joinA_of_joinB`). -/

/-- The residues mod 4. -/
def key (a : List ℤ) : List ℤ := a.map (· % 4)

/-- The residues the third candidate needs. -/
def need : List ℤ → List ℤ → List ℤ → List ℤ
  | e :: es, x :: xs, y :: ys => (-(e + x + y)) % 4 :: need es xs ys
  | _, _, _ => []

/-- The bucket of the residue vector `r`. -/
def bucket (Bk : List (List ℤ × List (List ℤ))) (r : List ℤ) : List (List ℤ) :=
  (Bk.lookup r).getD []

/-- `joinA` with the third candidate looked up by residues. -/
def joinB (C : ℤ) (E₀ : List ℤ) (A : List (List ℤ)) (Bk : List (List ℤ × List (List ℤ))) :
    Bool :=
  A.all fun a₁ => A.all fun a₂ => !all2 (pairPt C) a₁ a₂ ||
    (bucket Bk (need E₀ a₁ a₂)).all fun a₃ => !(all2 (pairPt C) a₁ a₃ &&
      all2 (pairPt C) a₂ a₃ && all4 (fullPt C) E₀ a₁ a₂ a₃)

/-- Every element of `A` has `E₀`'s length and lies in the bucket of its residues. -/
def bucketsOK (E₀ : List ℤ) (A : List (List ℤ)) (Bk : List (List ℤ × List (List ℤ))) : Bool :=
  A.all fun a => a.length == E₀.length && (bucket Bk (key a)).contains a

/-- `joinB` with the first candidate running over `O` only (to split it over declarations). -/
def joinBO (C : ℤ) (E₀ : List ℤ) (O A : List (List ℤ)) (Bk : List (List ℤ × List (List ℤ))) :
    Bool :=
  O.all fun a₁ => A.all fun a₂ => !all2 (pairPt C) a₁ a₂ ||
    (bucket Bk (need E₀ a₁ a₂)).all fun a₃ => !(all2 (pairPt C) a₁ a₃ &&
      all2 (pairPt C) a₂ a₃ && all4 (fullPt C) E₀ a₁ a₂ a₃)

theorem joinBO_drop_step {C : ℤ} {E₀ : List ℤ} {O A : List (List ℤ)}
    {Bk : List (List ℤ × List (List ℤ))} {n w : ℕ}
    (h1 : joinBO C E₀ ((O.drop n).take w) A Bk = true)
    (h2 : joinBO C E₀ (O.drop (n + w)) A Bk = true) : joinBO C E₀ (O.drop n) A Bk = true := by
  have e : (O.drop n).drop w = O.drop (n + w) := by simp [List.drop_drop]
  rw [← List.take_append_drop w (O.drop n), e]
  simp only [joinBO, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

theorem joinB_of_joinBO {C : ℤ} {E₀ : List ℤ} {A : List (List ℤ)}
    {Bk : List (List ℤ × List (List ℤ))} (h : joinBO C E₀ (A.drop 0) A Bk = true) :
    joinB C E₀ A Bk = true := by
  simpa [joinBO, joinB] using h

theorem key_eq_need {C : ℤ} : ∀ (e a b d : List ℤ), e.length = a.length →
    e.length = b.length → e.length = d.length → all4 (fullPt C) e a b d = true →
      key d = need e a b
  | [], [], [], [], _, _, _, _ => rfl
  | x :: e, y :: a, z :: b, w :: d, h1, h2, h3, h => by
    simp only [all4, Bool.and_eq_true] at h
    have hx := h.1
    simp only [fullPt, decide_eq_true_eq] at hx
    simp only [key, List.map_cons, need, List.cons.injEq]
    exact ⟨by omega, key_eq_need e a b d (by simpa using h1) (by simpa using h2)
      (by simpa using h3) h.2⟩
  | [], _ :: _, _, _, h, _, _, _ => by simp at h
  | [], [], _ :: _, _, _, h, _, _ => by simp at h
  | [], [], [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by simp at h

theorem joinA_of_joinB {C : ℤ} {E₀ : List ℤ} {A : List (List ℤ)}
    {Bk : List (List ℤ × List (List ℤ))} (hb : bucketsOK E₀ A Bk = true)
    (hj : joinB C E₀ A Bk = true) : joinA C E₀ A = true := by
  simp only [bucketsOK, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hb
  simp only [joinB, joinA, List.all_eq_true] at hj ⊢
  intro a₁ h₁ a₂ h₂
  have hj' := hj a₁ h₁ a₂ h₂
  cases hp : all2 (pairPt C) a₁ a₂
  · rfl
  · rw [hp, Bool.not_true, Bool.false_or, List.all_eq_true] at hj'
    rw [Bool.not_true, Bool.false_or, List.all_eq_true]
    intro a₃ h₃
    cases hc : (all2 (pairPt C) a₁ a₃ && all2 (pairPt C) a₂ a₃ && all4 (fullPt C) E₀ a₁ a₂ a₃)
    · rfl
    · have hf : all4 (fullPt C) E₀ a₁ a₂ a₃ = true := by
        simp only [Bool.and_eq_true] at hc; exact hc.2
      have hk := key_eq_need E₀ a₁ a₂ a₃ (hb a₁ h₁).1.symm (hb a₂ h₂).1.symm
        (hb a₃ h₃).1.symm hf
      have := hj' a₃ (hk ▸ (hb a₃ h₃).2)
      rw [hc] at this
      exact absurd this (by decide)

/-! ### Rows -/

/-- A row `Grp ms`, `λ ≥ 0`, with `quot ms ds` of fibre size `4c` and forms `as₁`, `as₂`
independent on its kernel (at `us₁`, `us₂`): no SDS when the lists `L0` (contraction,
`CosetRow` for `(k, λ, s)`) and `L1` (channels, `CosetRow` for `(n, 0, s₂)`) pass
`cosetListCheck`, `VL0`, `VL1` are their vectors and `kleinJoinV` finds no choice. -/
theorem not_hasSDS_of_kleinJoinRow {ms ds as₁ as₂ us₁ us₂ : List ℕ} {c k n t : ℕ}
    {lam s s₂ : ℤ} {L0 L1 : List (List ℕ)} {VL0 VL1 : List (List ℤ)} (hdv : Dvds ds ms)
    (hF₁ : FormOk 2 as₁ ms) (hF₂ : FormOk 2 as₂ ms)
    (hu₁ : quot ms ds hdv (Grp.ofList ms us₁) = 0) (hu₂ : quot ms ds hdv (Grp.ofList ms us₂) = 0)
    (h₁₁ : form 2 as₁ ms hF₁ (Grp.ofList ms us₁) = 1)
    (h₂₁ : form 2 as₂ ms hF₂ (Grp.ofList ms us₁) = 0)
    (h₁₂ : form 2 as₁ ms hF₁ (Grp.ofList ms us₂) = 0)
    (h₂₂ : form 2 as₂ ms hF₂ (Grp.ofList ms us₂) = 1)
    (hn : (n : ℤ) = k - lam) (hlam : 0 ≤ lam) (hrow : CosetRow ms ds (4 * c) k lam t s)
    (hrow₂ : CosetRow ms ds (4 * c) n 0 t s₂)
    (hc : onGrp ds (fun v add => cosetListCheck v add (4 * c) k lam t s L0) = true)
    (hx : onGrp ds (fun v add => cosetListCheck v add (4 * c) n 0 t s₂ L1) = true)
    (hv0 : onGrp ds (fun v add => decide (L0.map (vecOf v add t (4 * c)) = VL0)) = true)
    (hv1 : onGrp ds (fun v add => decide (L1.map (vecOf v add t (4 * c)) = VL1)) = true)
    (hj : onGrp ds (fun v add => kleinJoinV v add c VL0 VL1) = true)
    (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨-, hprod, -, -, -, -, hss⟩ := hrow
  obtain ⟨-, -, hn', hcop, htH, hpf, hss₂⟩ := hrow₂
  obtain ⟨hds, hc⟩ := onGrp_spec hc
  obtain ⟨hds2, hx⟩ := onGrp_spec hx
  obtain ⟨hds3, hv0⟩ := onGrp_spec hv0
  obtain ⟨hds4, hv1⟩ := onGrp_spec hv1
  obtain ⟨hds5, hj⟩ := onGrp_spec hj
  let _ : Fintype (Grp ds) := Grp.fintype ds hds
  have hφ := quot_surjective ms ds hdv
  have hcard : Fintype.card (Grp ms) = (4 * c) * Fintype.card (Grp ds) := by
    rw [Grp.card_eq, Grp.card_eq, hprod]
  have hnn : ((n : ℤ) - 0).toNat = n := by simp
  rw [hnn] at hcop hpf
  have hn0 : 0 < n := by omega
  refine @false_of_kleinJoin (Grp ms) (Grp ds) _ inst _ _ (Grp.indexed ds hds) k lam D hD
    (quot ms ds hdv) hφ c hcard (form 2 as₁ ms hF₁) (form 2 as₂ ms hF₂) _ _ hu₁ hu₂ h₁₁ h₂₁ h₁₂
    h₂₂ n hn hn0 hlam (by rw [Grp.card_eq]; exact hcop) t (by rw [Grp.card_eq]; exact htH)
    (fun p hp hpn => ?_) s s₂ (by rw [hss, Grp.card_eq, hprod]; push_cast; ring)
    (by simpa using hss₂) L0 L1 hc hx VL0 VL1 (of_decide_eq_true hv0) (of_decide_eq_true hv1) hj
  obtain ⟨f, -, hf⟩ := hpf p (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn)))
    (Nat.mod_eq_zero_of_dvd hpn) (isPrimeTD_of_prime hp)
  exact ⟨f, Grp.nsmul_eq_of_mod ds hf⟩

end SignedDifferenceSets
