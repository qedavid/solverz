module

public import SignedDifferenceSets.MaDescentFull
public import SignedDifferenceSets.ContractionCheck
public import SignedDifferenceSets.Rigid
public import SignedDifferenceSets.LinearMaps
public import SignedDifferenceSets.SelfConjugacyCheck

/-!
# Rule E: the even contraction to `Z2 × Z2 × V` and its rigid half (R87)

Let `G` map onto `ZMod 4 × ZMod 8 × V` with `2` self-conjugate on `V` and `4 ∣ n`. Ma's step
(`Ma.dvd_contract_sub`, `b = 1`) on the two cyclic quotients `(a, b, w) ↦ (b, w)` and
`(a, b, w) ↦ (2a + b, w)` gives two parity relations whose sum makes every coset sum `Y` on
`H = (ZMod 2 × ZMod 2) × V` even (`even_contract`, E1; `key` is the F₂ step). If `n = 4m²`, every
prime of `m` is self-conjugate on `H` and `gcd(|H|, m) = 1`, then `Z = Y / 2` has autocorrelation
`m²·[g = 0] + 2λc` and the rigidity lemma (`Rigid.eq_rigid`) gives `Z = b + ε m [h]`, so
`|H| b + ε m = ±s/2` with `|b|, |b + ε m| ≤ 4c` (`not_hasSDS`, E2). `boxCheck` rules every
such `(b, ε)` out on a row (`RuleECert.not_hasSDS`). Source: the contrast ideator's Rule E,
checked by R87.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace RuleE

open Ma

/-! ### The F₂ step -/

theorem sum_z4 (F : ZMod 4 → ℤ) : ∑ a, F a = F 0 + F 1 + F 2 + F 3 := Fin.sum_univ_four F

theorem sum_z8 (F : ZMod (4 * 2) → ℤ) :
    ∑ a, F a = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 :=
  Fin.sum_univ_eight F

/-- `a ↦ 2a` from `ZMod 4` to `ZMod 8`. -/
def tw : ZMod 4 →+ ZMod (4 * 2) := zmodMul 4 (4 * 2) 2 (by decide)

theorem tw_apply (a : ZMod 4) : tw a = 2 * ((a.val : ℕ) : ZMod (4 * 2)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [tw, zmodMul_natCast]
  push_cast
  ring

/-- E1's F₂ step: the two parity relations of Ma's step make every sum over a coset of
`2·(ZMod 4 × ZMod 8)` even. -/
theorem key (g : ZMod 4 → ZMod (4 * 2) → ℤ)
    (h1 : ∀ β : ZMod (4 * 2),
      (2 : ℤ) ∣ (∑ a, ∑ b, if b = β + ((4 : ℕ) : ZMod (4 * 2)) then g a b else 0) -
        ∑ a, ∑ b, if b = β then g a b else 0)
    (h2 : ∀ γ : ZMod (4 * 2),
      (2 : ℤ) ∣ (∑ a, ∑ b, if tw a + b = γ + ((4 : ℕ) : ZMod (4 * 2)) then g a b else 0) -
        ∑ a, ∑ b, if tw a + b = γ then g a b else 0)
    (a0 b0 : ZMod 2) :
    (2 : ℤ) ∣ ∑ a, ∑ b,
      if ((a.cast : ZMod 2), (b.cast : ZMod 2)) = (a0, b0) then g a b else 0 := by
  have e0 := h1 0; have e1 := h1 1; have e2 := h1 2; have e3 := h1 3
  have f0 := h2 0; have f1 := h2 1; have f2 := h2 2; have f3 := h2 3
  simp only [sum_z4, sum_z8, tw_apply, Nat.cast_ofNat] at e0 e1 e2 e3 f0 f1 f2 f3 ⊢
  fin_cases a0 <;> fin_cases b0 <;>
  simp (config := {decide := true}) at e0 e1 e2 e3 f0 f1 f2 f3 ⊢ <;> omega

/-! ### The maps -/

variable {V : Type} [AddCommGroup V]

/-- `(a, b, w) ↦ (b, w)`. -/
def pr1 : ZMod 4 × ZMod 8 × V →+ ZMod (4 * 2) × V := AddMonoidHom.snd _ _

/-- `(a, b, w) ↦ (2a + b, w)`. -/
def pr2 : ZMod 4 × ZMod 8 × V →+ ZMod (4 * 2) × V :=
  AddMonoidHom.prod
    (tw.comp (AddMonoidHom.fst _ _) +
      (AddMonoidHom.fst (ZMod (4 * 2)) V).comp (AddMonoidHom.snd (ZMod 4) (ZMod 8 × V)))
    ((AddMonoidHom.snd (ZMod 8) V).comp (AddMonoidHom.snd _ _))

/-- `(a, b, w) ↦ ((a mod 2, b mod 2), w)`. -/
def red : ZMod 4 × ZMod 8 × V →+ (ZMod 2 × ZMod 2) × V :=
  AddMonoidHom.prod
    (AddMonoidHom.prod
      ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.fst _ _))
      ((ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom.comp
        ((AddMonoidHom.fst (ZMod 8) V).comp (AddMonoidHom.snd _ _))))
    ((AddMonoidHom.snd (ZMod 8) V).comp (AddMonoidHom.snd _ _))

theorem pr1_apply (a : ZMod 4) (b : ZMod 8) (w : V) : pr1 (a, b, w) = (b, w) := rfl

theorem pr2_apply (a : ZMod 4) (b : ZMod 8) (w : V) :
    pr2 (a, b, w) = (tw a + (b : ZMod (4 * 2)), w) := rfl

theorem red_apply (a : ZMod 4) (b : ZMod 8) (w : V) :
    red (a, b, w) = (((a.cast : ZMod 2), (b.cast : ZMod 2)), w) := rfl

theorem pr1_surjective : Function.Surjective (pr1 (V := V)) := fun ⟨b, w⟩ => ⟨(0, b, w), rfl⟩

theorem pr2_surjective : Function.Surjective (pr2 (V := V)) := fun ⟨b, w⟩ =>
  ⟨(0, b, w), by rw [pr2_apply, map_zero, zero_add]⟩

theorem red_surjective : Function.Surjective (red (V := V)) := fun ⟨⟨x, y⟩, w⟩ =>
  ⟨((x.val : ZMod 4), (y.val : ZMod 8), w), by
    rw [red_apply]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
    · simp only [ZMod.cast_natCast (by decide : 2 ∣ 4), ZMod.cast_natCast (by decide : 2 ∣ 8),
        ZMod.natCast_zmod_val]⟩

-- the sums over `V` need `Fintype V`
set_option linter.unusedFintypeInType false in
/-- A coset sum along `ψ (a, b, w) = (u a b, w)` as a double sum over `ZMod 4 × ZMod 8`. -/
theorem contract_eq [Fintype V] [DecidableEq V] {G T : Type} [AddCommGroup G] [Fintype G]
    [AddCommGroup T] [DecidableEq T] (ψ : ZMod 4 × ZMod 8 × V →+ T × V) (u : ZMod 4 → ZMod 8 → T)
    (hψ : ∀ a b w, ψ (a, b, w) = (u a b, w)) (φ : G →+ ZMod 4 × ZMod 8 × V)
    (D : G → SignType) (β : T) (v : V) :
    contract (ψ.comp φ) D (β, v) =
      ∑ a, ∑ b, if u a b = β then contract φ D (a, b, v) else 0 := by
  rw [contract_comp, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hψ, Prod.mk.injEq]
  split_ifs with hb <;> simp [hb]

/-! ### E1: the even contraction -/

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- E1: with `G ↠ ZMod 4 × ZMod 8 × V`, `2` self-conjugate on `V` and `4 ∣ k − λ`, the coset
sums on `(ZMod 2 × ZMod 2) × V` are even. -/
theorem even_contract [Fintype V] [DecidableEq V] {i c k : ℕ} {lam : ℤ}
    {φ : G →+ ZMod 4 × ZMod 8 × V}
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * Fintype.card (ZMod 4 × ZMod 8 × V))
    (hi : 0 < i) (hc : ∀ x : V, 2 ^ i • x = -x) (hn : (2 : ℤ) ^ 2 ∣ (k : ℤ) - lam)
    {D : G → SignType} (hD : IsSDS k lam D) (y : (ZMod 2 × ZMod 2) × V) :
    (2 : ℤ) ∣ contract (red.comp φ) D y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc1 : Fintype.card G = (4 * c) * Fintype.card (ZMod (4 * 2) × V) := by
    rw [hcard]
    simp only [Fintype.card_prod, ZMod.card]
    ring
  have M (ψ : ZMod 4 × ZMod 8 × V →+ ZMod (4 * 2) × V) (hψ : Function.Surjective ψ)
      (x : ZMod (4 * 2)) (w : V) :
      (2 : ℤ) ∣ contract ((ψ.comp φ)) D (x + ((4 : ℕ) : ZMod (4 * 2)), w) -
        contract (ψ.comp φ) D (x, w) := by
    have := Ma.dvd_contract_sub (p := 2) (r := 4) (e := 2) (b := 1)
      (show Function.Surjective (ψ.comp φ) from hψ.comp hφ) hc1
      (by norm_num) hi hc hn (by norm_num) MaRows.cycloFactsP2R4 hD x w
    simpa using this
  obtain ⟨⟨x, y⟩, v⟩ := y
  have h1 (β : ZMod (4 * 2)) := M pr1 pr1_surjective β v
  have h2 (γ : ZMod (4 * 2)) := M pr2 pr2_surjective γ v
  simp only [contract_eq pr1 (fun _ b => b) pr1_apply,
    contract_eq pr2 (fun a b => tw a + (b : ZMod (4 * 2))) pr2_apply] at h1 h2
  rw [contract_eq red (fun a b => ((a.cast : ZMod 2), (b.cast : ZMod 2))) red_apply]
  exact key (fun a b => contract φ D (a, b, v)) h1 h2 x y

/-! ### E2: the rigid half -/

/-- `(b, ε)` with `|b|, |b + ε m| ≤ C / 2` and `N b + ε m = ±s₂` do not exist. -/
def boxCheck (N C m s₂ : ℤ) : Bool :=
  (List.range (2 * C.toNat + 1)).all fun j => [1, -1].all fun ε =>
    !(decide (2 * |(j : ℤ) - C| ≤ C) && decide (2 * |(j : ℤ) - C + ε * m| ≤ C) &&
      (decide (N * ((j : ℤ) - C) + ε * m = s₂) || decide (N * ((j : ℤ) - C) + ε * m = -s₂)))

theorem boxCheck_spec {N C m s₂ : ℤ} (h : boxCheck N C m s₂ = true) (b ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hb : 2 * |b| ≤ C) (hbm : 2 * |b + ε * m| ≤ C) :
    N * b + ε * m ≠ s₂ ∧ N * b + ε * m ≠ -s₂ := by
  have hC : 0 ≤ C := le_trans (by positivity) hb
  have hj : (b + C).toNat ∈ List.range (2 * C.toNat + 1) := by
    rw [List.mem_range]
    have := abs_le.1 (show |b| ≤ C by linarith)
    omega
  have hbj : (((b + C).toNat : ℕ) : ℤ) - C = b := by
    have := abs_le.1 (show |b| ≤ C by linarith)
    omega
  have := List.all_eq_true.1 h _ hj
  rw [hbj] at this
  rcases hε with rfl | rfl
  · have h' := List.all_eq_true.1 this 1 (by simp)
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.or_eq_false_iff] at h'
    omega
  · have h' := List.all_eq_true.1 this (-1) (by simp)
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.or_eq_false_iff] at h'
    omega

/-- Rule E (E1 + E2): no SDS on `G ↠ ZMod 4 × ZMod 8 × V` with `2` self-conjugate on `V`,
`k − λ = 4m²`, every prime of `m` self-conjugate on `H = (ZMod 2 × ZMod 2) × V`, `gcd(|H|, m) = 1`,
when no `(b, ε)` has `|H| b + ε m = ±s/2` and `|b|, |b + ε m| ≤ 4c`. -/
theorem not_hasSDS [Fintype V] {i c k m : ℕ} {lam : ℤ} {φ : G →+ ZMod 4 × ZMod 8 × V}
    (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * Fintype.card (ZMod 4 × ZMod 8 × V))
    (hi : 0 < i) (hc : ∀ x : V, 2 ^ i • x = -x) (hm0 : m ≠ 0)
    (hn : (k : ℤ) - lam = 4 * ((m : ℤ) * m))
    (hsc : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m : ℤ) →
      ∃ j : ℕ, 0 < j ∧ ∀ x : (ZMod 2 × ZMod 2) × V, p ^ j • x = -x)
    (hcop : IsCoprime (Fintype.card ((ZMod 2 × ZMod 2) × V) : ℤ) m)
    {s s₂ : ℤ} (hs : s * s = k + lam * ((Fintype.card G : ℤ) - 1)) (hs₂ : s = 2 * s₂)
    (hbox : ∀ b ε : ℤ, (ε = 1 ∨ ε = -1) → 2 * |b| ≤ 8 * c → 2 * |b + ε * m| ≤ 8 * c →
      (Fintype.card ((ZMod 2 × ZMod 2) × V) : ℤ) * b + ε * m ≠ s₂ ∧
        (Fintype.card ((ZMod 2 × ZMod 2) × V) : ℤ) * b + ε * m ≠ -s₂) :
    ¬ HasSDS G k lam := by
  classical
  rintro ⟨D, hD⟩
  set H := (ZMod 2 × ZMod 2) × V
  set χ : G →+ H := red.comp φ with hχdef
  have hχ : Function.Surjective χ := red_surjective.comp hφ
  have hcardH : Fintype.card G = (8 * c) * Fintype.card H := by
    rw [hcard]
    simp only [H, Fintype.card_prod, ZMod.card]
    ring
  set Y := contract χ D with hYdef
  have hev : ∀ y, (2 : ℤ) ∣ Y y :=
    even_contract hφ hcard hi hc (by rw [hn]; exact ⟨(m : ℤ) * m, by ring⟩) hD
  set Z : H → ℤ := fun y => Y y / 2 with hZdef
  have hZ : ∀ y, Y y = 2 * Z y := fun y => (Int.mul_ediv_cancel' (hev y)).symm
  have hY : ∀ g, ∑ h, Y h * Y (h + g) =
      (if g = 0 then (k : ℤ) - lam else 0) + lam * ((8 * c : ℕ) : ℤ) := by
    intro g
    by_cases hg : g = 0
    · subst hg
      simp only [add_zero, ite_true]
      rw [hD.contract_sq χ, card_fibre_eq hχ hcardH, Nat.cast_sub (one_le_of_card hcardH),
        Nat.cast_one]
      ring
    · rw [hD.contract_autocorr χ g hg, card_fibre_eq hχ hcardH, ite_eq_right hg, zero_add]
  have ha : ∀ g, ∑ h, Z h * Z (h + g) =
      (if g = 0 then (m : ℤ) * m else 0) + 2 * lam * c := by
    intro g
    have e : ∑ h, Y h * Y (h + g) = 4 * ∑ h, Z h * Z (h + g) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by rw [hZ h, hZ (h + g)]; ring
    have := hY g
    rw [e, hn] at this
    push_cast at this
    split_ifs at this ⊢ <;> linarith
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast hm0
  have hH1 : ∃ g : H, g ≠ 0 := ⟨((1, 0), 0), fun h => by
    have := congrArg (fun z : H => z.1.1) h
    simp at this⟩
  have hN : 2 ≤ Fintype.card H := by
    obtain ⟨g, hg⟩ := hH1
    exact Fintype.one_lt_card_iff.2 ⟨g, 0, hg⟩
  have hcong := Rigid.congr_mod_of_selfConj hm ha hsc hcop hH1
  obtain ⟨b, h0, ε, hε, hform⟩ := Rigid.eq_rigid hm ha hcong hN
  -- `Σ Z = ±s₂`
  have hsq : (∑ y, Z y) * (∑ y, Z y) = s₂ * s₂ := by
    rw [sum_mul_sum_eq, Finset.sum_congr rfl fun g _ => ha g, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ 0, ite_eq_left (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have h4 : 4 * (s₂ * s₂) = k + lam * ((Fintype.card G : ℤ) - 1) := by rw [← hs, hs₂]; ring
    rw [hcardH] at h4
    push_cast at h4
    refine mul_left_cancel₀ (four_ne_zero (α := ℤ)) ?_
    linear_combination -(h4 + hn)
  have hsum : ∑ y, Z y = (Fintype.card H : ℤ) * b + ε * m := by
    rw [Finset.sum_congr rfl fun y _ => hform y, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ h0, ite_eq_left (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  -- the box
  have hbx : ∀ y, 2 * |Z y| ≤ 8 * c := by
    intro y
    have h1 := abs_contract_le χ D y
    rw [card_fibre_eq hχ hcardH] at h1
    have h2 : |Y y| = 2 * |Z y| := by rw [hZ y, abs_mul]; norm_num
    have h3 : |Y y| ≤ ((8 * c : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  obtain ⟨y1, hy1⟩ : ∃ y, y ≠ h0 := by
    obtain ⟨g, hg⟩ := hH1
    by_cases h : h0 = 0
    · exact ⟨g, h ▸ hg⟩
    · exact ⟨0, fun e => h e.symm⟩
  have hb1 := hbx y1
  have hb0 := hbx h0
  rw [hform y1, ite_eq_right hy1, add_zero] at hb1
  rw [hform h0, ite_eq_left rfl] at hb0
  obtain ⟨hne1, hne2⟩ := hbox b ε hε hb1 hb0
  rcases mul_self_eq_mul_self_iff.1 hsq with h | h <;> rw [hsum] at h
  · exact hne1 h
  · exact hne2 h

end RuleE

/-! ### Rows -/

/-- A Rule E certificate: `2^i ≡ −1` on `V = Grp ks`, `m = p^e` with `p^j ≡ −1` on
`Grp (2 :: ks)`, the sign sum `s`, and the map `Grp ms → Grp (4 :: 8 :: ks)` (forms `A`,
preimages `P`). -/
structure RuleECert where
  i : ℕ
  p : ℕ
  e : ℕ
  j : ℕ
  s : ℤ
  ks : List ℕ
  A : List (List ℕ)
  P : List (List ℕ)
  deriving DecidableEq

/-- `c = |G| / (32 |V|)`. -/
def RuleECert.c (w : Row) (r : RuleECert) : ℕ := w.ms.prod / (32 * r.ks.prod)

/-- Rule E's hypotheses and its box test on the row. -/
def RuleECert.Ok (w : Row) (r : RuleECert) : Prop :=
  0 < r.i ∧ 0 < r.j ∧ 0 < r.e ∧ (∀ x ∈ w.ms, 0 < x) ∧ r.ks ≠ [] ∧
    (∀ d ∈ r.ks, d ∣ 2 ^ r.i + 1) ∧ (∀ d ∈ 2 :: r.ks, d ∣ r.p ^ r.j + 1) ∧ IsPrimeTD r.p ∧
    Nat.Coprime (4 * r.ks.prod) (r.p ^ r.e) ∧ MapOk w.ms (4 :: 8 :: r.ks) r.A ∧
    SurjCert w.ms (4 :: 8 :: r.ks) r.A r.P ∧ 32 * r.ks.prod ∣ w.ms.prod ∧
    (w.k : ℤ) - w.lam = 4 * ((r.p ^ r.e : ℕ) * (r.p ^ r.e : ℕ) : ℤ) ∧
    r.s * r.s = w.k + w.lam * ((w.ms.prod : ℤ) - 1) ∧ r.s % 2 = 0 ∧
    RuleE.boxCheck (4 * r.ks.prod) (8 * r.c w) (r.p ^ r.e : ℕ) (r.s / 2) = true

instance RuleECert.instDecidableOk (w : Row) (r : RuleECert) : Decidable (r.Ok w) := by
  unfold RuleECert.Ok; infer_instance

/-- A row Rule E kills has no SDS, whatever `Fintype` instance its group carries. -/
theorem RuleECert.not_hasSDS {w : Row} {r : RuleECert} (h : r.Ok w)
    (inst : Fintype (Grp w.ms)) : ¬ @HasSDS (Grp w.ms) _ inst w.k w.lam := by
  obtain ⟨hi, hj, he, -, hne, hks, hpj, hp, hcop, hmap, hsurj, hprod, hn, hs, hs2, hbox⟩ := h
  unfold RuleECert.c at hbox
  generalize hL : r.ks = L at hne hks hpj hcop hmap hsurj hprod hbox
  obtain ⟨k₀, ks, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hp' := hp.prime
  let _ : Fintype (Grp (k₀ :: ks)) :=
    Grp.fintype _ fun d hd => Nat.pos_of_dvd_of_pos (hks d hd) (by positivity)
  let φ : Grp w.ms →+ ZMod 4 × ZMod 8 × Grp (k₀ :: ks) :=
    linMap w.ms (4 :: 8 :: k₀ :: ks) r.A hmap
  have hφ : Function.Surjective φ := linMap_surjective hmap hsurj
  have hcardV : Fintype.card (ZMod 4 × ZMod 8 × Grp (k₀ :: ks)) = 32 * (k₀ :: ks).prod := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Grp.card_eq]; ring
  have hcardH : Fintype.card ((ZMod 2 × ZMod 2) × Grp (k₀ :: ks)) = 4 * (k₀ :: ks).prod := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Grp.card_eq]
  have hcard : Fintype.card (Grp w.ms) = w.ms.prod / (32 * (k₀ :: ks).prod) *
      Fintype.card (ZMod 4 × ZMod 8 × Grp (k₀ :: ks)) := by
    rw [hcardV, Grp.card_eq, Nat.div_mul_cancel hprod]
  have hconj (x : Grp (k₀ :: ks)) : 2 ^ r.i • x = -x := by
    have := Grp.nsmul_eq_zero (N := 2 ^ r.i + 1) (k₀ :: ks) hks x
    rw [add_smul, one_smul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hsc : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ ((r.p ^ r.e : ℕ) : ℤ) →
      ∃ j : ℕ, 0 < j ∧ ∀ x : (ZMod 2 × ZMod 2) × Grp (k₀ :: ks), q ^ j • x = -x := by
    intro q hq hqd
    have hqp : q = r.p :=
      (Nat.prime_dvd_prime_iff_eq hq hp').1 (hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 hqd))
    subst hqp
    refine ⟨r.j, hj, fun x => ?_⟩
    have h2 : 2 ∣ r.p ^ r.j + 1 := hpj 2 List.mem_cons_self
    have hz2 (a : ZMod 2) : r.p ^ r.j • a = -a := by
      have := zmod_nsmul_eq_zero h2 a
      rw [add_smul, one_smul] at this
      exact eq_neg_of_add_eq_zero_left this
    have hV : ∀ d ∈ k₀ :: ks, d ∣ r.p ^ r.j + 1 := fun d hd => hpj d (List.mem_cons_of_mem _ hd)
    have hzV := Grp.nsmul_eq_zero (N := r.p ^ r.j + 1) (k₀ :: ks) hV x.2
    rw [add_smul, one_smul] at hzV
    exact Prod.ext (Prod.ext (hz2 _) (hz2 _)) (eq_neg_of_add_eq_zero_left hzV)
  have hcop' : IsCoprime (Fintype.card ((ZMod 2 × ZMod 2) × Grp (k₀ :: ks)) : ℤ)
      ((r.p ^ r.e : ℕ) : ℤ) := by
    rw [hcardH]; exact Nat.isCoprime_iff_coprime.2 hcop
  refine RuleE.not_hasSDS hφ hcard hi hconj (m := r.p ^ r.e) (pow_ne_zero _ hp'.ne_zero) hn hsc
    hcop'
    (s := r.s) (s₂ := r.s / 2) (by rw [hs, Grp.card_eq]) (by omega) ?_
  intro b ε hε hb hbm
  rw [hcardH]
  have := RuleE.boxCheck_spec hbox b ε hε (by exact_mod_cast hb) (by exact_mod_cast hbm)
  push_cast at this ⊢
  exact this

end SignedDifferenceSets
