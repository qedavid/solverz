module

public import SignedDifferenceSets.RuleT

/-!
# Rule T on any quotient `ZMod p × ZMod r` (join ideator Angle 1, review R84)

`RuleT` reads Tan's multiplier (C77) on direction `0` of `(ZMod p × ZMod p) × ZMod r`, fibre `p`.
Here `ψ : G →+ ZMod p × ZMod r` is any onto map with fibres `c`, and `ℓ_w(a) = F(a, w)` the
contraction. Then `|ℓ| ≤ c`, autocorrelation `n [g = 0, s = 0] + λ c`, and C77 through the CRT
(`quot_shift`) gives the same shift law. With `q ∣ ℓ_w(a) − ℓ_w(0)` the divided deviations
`(ℓ − ℓ(0))/q` lie in `[−B, B]` with spread `≤ B` once `2c < q (B + 1)` (`B = ⌊2c/q⌋`), so
`RuleT.false_of_search` applies unchanged (`false_of_lines_c`, `false_of_shift_c`).
Rows: `not_hasSDS_quot` (`q` given), `not_hasSDS_quot_sc` (`q = p` by Ma's step, C21).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace RuleTQuot

open RuleT Tomography CosetOwnership ChannelMultiplier

section Lines

variable {p r : ℕ} [hp : Fact p.Prime] [NeZero r]

/-- `RuleT.false_of_lines` with `|ℓ| ≤ c` and the box `B = ⌊2c/q⌋` (`2c < q (B + 1)`). -/
theorem false_of_lines_c {c q M B t : ℕ} {N μ : ℤ} {reps lab : List ℕ}
    (ℓ : ZMod r → ZMod p → ℤ) (hq0 : 0 < q) (hqB : 2 * c < q * (B + 1))
    (hM : (q : ℤ) ^ 2 * M = N)
    (hb : ∀ w a, |ℓ w a| ≤ c) (hc : ∀ w a, (q : ℤ) ∣ ℓ w a - ℓ w 0)
    (hA : ∀ g s, ∑ w, corr (ℓ w) (ℓ (w + g)) s = (if g = 0 ∧ s = 0 then N else 0) + μ)
    (hinv : ∀ w a, ℓ ((t : ZMod r) * w) a - ℓ ((t : ZMod r) * w) 0 = ℓ w a - ℓ w 0)
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) : False := by
  set y : ZMod r → ZMod p → ℤ := fun w a => (ℓ w a - ℓ w 0) / q with hy
  have hqy : ∀ w a, (q : ℤ) * y w a = ℓ w a - ℓ w 0 := fun w a => by
    simp only [hy]; rw [Int.mul_ediv_cancel' (hc w a)]
  have hℓ : ∀ w, ℓ w = fun a => ℓ w 0 + q * y w a := fun w => funext fun a => by
    rw [hqy]; ring
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq0
  have hB : (2 : ℤ) * c < q * (B + 1) := by exact_mod_cast hqB
  refine false_of_search (M := M) (B := B) (t := t) y (fun w => by simp [hy]) (fun w a => ?_)
    (fun w a b => ?_) (fun w => ?_) (fun g s => ?_) hlab hs
  · have h1 := abs_le.1 (hb w a)
    have h2 := abs_le.1 (hb w 0)
    have e := hqy w a
    rw [abs_le]
    constructor
    · by_contra h
      have h' : y w a + (B + 1) ≤ 0 := by omega
      nlinarith [mul_le_mul_of_nonneg_left h' hq'.le]
    · by_contra h
      have h' : (B : ℤ) + 1 ≤ y w a := by omega
      nlinarith [mul_le_mul_of_nonneg_left h' hq'.le]
  · have h1 := abs_le.1 (hb w a)
    have h2 := abs_le.1 (hb w b)
    have e1 := hqy w a
    have e2 := hqy w b
    by_contra h
    have h' : (B : ℤ) + 1 ≤ y w a - y w b := by omega
    nlinarith [mul_le_mul_of_nonneg_left h' hq'.le]
  · funext a
    simp only [hy]
    rw [hinv]
  · have e : ∀ w, corr (ℓ w) (ℓ (w + g)) s - corr (ℓ w) (ℓ (w + g)) 0 =
        (q : ℤ) ^ 2 * (corr (y w) (y (w + g)) s - corr (y w) (y (w + g)) 0) := by
      intro w
      rw [hℓ w, hℓ (w + g), corr_affine_q, corr_affine_q]
      ring
    have h2 : (q : ℤ) ^ 2 * ∑ w, (corr (y w) (y (w + g)) s - corr (y w) (y (w + g)) 0) =
        (q : ℤ) ^ 2 * (if g = 0 ∧ s ≠ 0 then -(M : ℤ) else 0) := by
      rw [mul_sum, ← sum_congr rfl fun w _ => e w, sum_sub_distrib, hA, hA]
      by_cases hg : g = 0 <;> by_cases hs0 : s = 0 <;> simp [hg, hs0, ← hM]
    exact mul_left_cancel₀ (by positivity) h2

/-- `RuleT.false_of_shift` with `|ℓ| ≤ c` and `2c < q (B + 1)`. -/
theorem false_of_shift_c (hr : r.Prime) {c q M B t : ℕ} {N μ : ℤ} {reps lab : List ℕ}
    (ℓ : ZMod r → ZMod p → ℤ) (hq0 : 0 < q) (hqB : 2 * c < q * (B + 1))
    (hM : (q : ℤ) ^ 2 * M = N)
    (hb : ∀ w a, |ℓ w a| ≤ c) (hc : ∀ w a, (q : ℤ) ∣ ℓ w a - ℓ w 0)
    (hA : ∀ g s, ∑ w, corr (ℓ w) (ℓ (w + g)) s = (if g = 0 ∧ s = 0 then N else 0) + μ)
    (ht1 : (t : ZMod r) ≠ 1) (g' : ZMod r)
    (hsh : ∀ w a, ℓ ((t : ZMod r) * w) a - ℓ ((t : ZMod r) * w) 0 =
      ℓ (w - g') a - ℓ (w - g') 0)
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) : False := by
  have : Fact r.Prime := ⟨hr⟩
  set u : ZMod r := (t : ZMod r) with hu
  have hu1 : u - 1 ≠ 0 := sub_ne_zero.2 ht1
  set z : ZMod r := -(u * g') * (u - 1)⁻¹ with hzdef
  have hz : (u - 1) * z = -(u * g') := by
    rw [hzdef, show (u - 1) * (-(u * g') * (u - 1)⁻¹) = -(u * g') * ((u - 1) * (u - 1)⁻¹) by
      ring, mul_inv_cancel₀ hu1, mul_one]
  refine false_of_lines_c (μ := μ) (fun w => ℓ (w + z)) hq0 hqB hM (fun w a => hb _ a)
    (fun w a => hc _ a) (fun g s => ?_) (fun w a => ?_) hlab hs
  · rw [← hA g s]
    exact Fintype.sum_equiv (Equiv.addRight z) _ _ fun w => by
      simp only [Equiv.coe_addRight, add_right_comm]
  · have h := hsh (w + z + g') a
    have e1 : u * (w + z + g') = u * w + z := by linear_combination hz
    have e2 : w + z + g' - g' = w + z := by ring
    rw [e1, e2] at h
    exact h

end Lines

/-! ### Tan's multiplier on any quotient `ZMod p × ZMod r` -/

section Bridge

variable {p r : ℕ} [hp : Fact p.Prime] [NeZero r]
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The quotient read on `ZMod (p r)` through the CRT. -/
def quotMap (h : Nat.Coprime p r) (ψ : G →+ ZMod p × ZMod r) : G →+ ZMod (p * r) :=
  (ZMod.chineseRemainder h).symm.toRingHom.toAddMonoidHom.comp ψ

omit [NeZero r] in
theorem contract_quotMap (h : Nat.Coprime p r) (ψ : G →+ ZMod p × ZMod r)
    (D : G → SignType) (x : ZMod (p * r)) :
    contract (quotMap h ψ) D x = contract ψ D (ZMod.chineseRemainder h x) := by
  unfold contract
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact (ZMod.chineseRemainder h).symm_apply_eq

omit [NeZero r] in
/-- **Tan's multiplier on a quotient.** For `ψ` onto with fibres `c` and `t ≡ 1 (mod p)`
meeting Tan's hypothesis, `F(a, t w) − F(0, t w) = F(a, w − g') − F(0, w − g')`. -/
theorem quot_shift {k c : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D) (hr : r.Prime)
    (hpr : p ≠ r) (ψ : G →+ ZMod p × ZMod r) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * (p * r)) (hn : 0 < (k : ℤ) - lam)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (t : ℕ) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ p * r ∧ t % (p * r) ≡ q ^ e [MOD (p * r) / q ^ a]) :
    ∃ g' : ZMod r, ∀ w a, contract ψ D (a, (t : ZMod r) * w) - contract ψ D (0, (t : ZMod r) * w) =
      contract ψ D (a, w - g') - contract ψ D (0, w - g') := by
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp.out hr).2 hpr
  have : NeZero (p * r) := ⟨Nat.mul_ne_zero hp.out.ne_zero hr.ne_zero⟩
  set e := ZMod.chineseRemainder hcop with hedef
  set T := ZMod.unitOfCoprime t ht
  have hTv : (T : ZMod (p * r)) = t := ZMod.coe_unitOfCoprime t ht
  have hsurj : Function.Surjective (quotMap hcop ψ) := fun x => by
    obtain ⟨y, hy⟩ := hψ (e x)
    refine ⟨y, ?_⟩
    simp only [quotMap, AddMonoidHom.coe_comp, Function.comp_apply, hy]
    exact e.symm_apply_apply x
  obtain ⟨g, hg, C, hC, hsh⟩ := hD.exists_channel_shift (p := p) (r := r) (c := c)
    (m := p * r) rfl hr hpr (quotMap hcop ψ) hsurj hcard hn hnr T (by rw [hTv]; exact hT)
    fun q hq' hqn => by
      obtain ⟨a, e', h1, h2⟩ := hq q hq' hqn
      exact ⟨a, e', h1, by rw [hTv, ZMod.val_natCast]; exact h2⟩
  have hdiff := ChannelMultiplier.sub_eq_of_shift (w := r) (by rw [hTv]; exact hT) hC hsh
  have hnat : ∀ n : ℕ, e (n : ZMod (p * r)) = ((n : ZMod p), (n : ZMod r)) := fun n => by
    rw [map_natCast]; rfl
  have her : e (r : ZMod (p * r)) = ((r : ZMod p), 0) := by rw [hnat, ZMod.natCast_self]
  have hr0 : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hpr ((Nat.prime_dvd_prime_iff_eq hp.out hr).1 h)
  have ht1 : (t : ZMod p) = 1 := by
    have := congrArg (fun z => (e z).1) hT
    simp only [map_mul, Prod.fst_mul, her, hnat] at this
    exact mul_left_cancel₀ hr0 (this.trans (mul_one _).symm)
  have hg1 : (e g).1 = 0 := by
    have := congrArg (fun z => (e z).1) hg
    simp only [map_mul, Prod.fst_mul, her, map_zero, Prod.fst_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hr0
  refine ⟨(e g).2, fun w a => ?_⟩
  set i : ℕ := (a * (r : ZMod p)⁻¹).val
  have hi : (i : ZMod p) * r = a := by
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  set x := e.symm (0, w)
  have ex : e x = (0, w) := e.apply_symm_apply _
  have h := hdiff x i
  rw [contract_quotMap, contract_quotMap, contract_quotMap, contract_quotMap] at h
  have e1 : e ((T : ZMod (p * r)) * x + i * r) = (a, (t : ZMod r) * w) := by
    rw [map_add, map_mul, map_mul, hTv, hnat, hnat, ex, her]
    ext <;> simp [ht1, hi]
  have e2 : e ((T : ZMod (p * r)) * x) = (0, (t : ZMod r) * w) := by
    rw [map_mul, hTv, hnat, ex]
    ext <;> simp
  have e3 : e (x - g + i * r) = (a, w - (e g).2) := by
    rw [map_add, map_sub, map_mul, hnat, ex, her]
    ext <;> simp [hg1, hi]
  have e4 : e (x - g) = (0, w - (e g).2) := by
    rw [map_sub, ex]
    ext <;> simp [hg1]
  rw [e1, e2, e3, e4] at h
  exact h

/-- Ma's step (C21) on a quotient `ZMod p × ZMod r` with `p` self-conjugate mod `r`. -/
theorem quot_congr {k c i : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (ψ : G →+ ZMod p × ZMod r) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * (p * r)) (hn : (p : ℤ) ^ 2 ∣ (k : ℤ) - lam) (hi : 0 < i)
    (hc : ∀ x : ZMod r, p ^ i • x = -x) (hcert : CycloFacts p 1) (w : ZMod r) (a : ZMod p) :
    (p : ℤ) ∣ contract ψ D (a, w) - contract ψ D (0, w) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have key : ∀ (m : ℕ) (_ : m = 1 * p) [NeZero m] (φ : G →+ ZMod m × ZMod r),
      Function.Surjective φ → Fintype.card G = c * Fintype.card (ZMod m × ZMod r) →
      ∀ x w, (p : ℤ) ∣ contract φ D (x + 1, w) - contract φ D (x, w) := by
    intro m hm
    subst hm
    intro _ φ hφ hcard' x w
    have h := Ma.dvd_contract_sub (r := 1) (e := 2) (b := 1) (c := c) hφ hcard' one_pos hi hc
      hn (by norm_num) hcert hD x w
    simpa using h
  have step := key p (one_mul p).symm ψ hψ (by rw [hcard]; simp [ZMod.card])
  have hind : ∀ t : ℕ, (p : ℤ) ∣ contract ψ D ((t : ZMod p), w) - contract ψ D (0, w) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have e : contract ψ D (((t + 1 : ℕ) : ZMod p), w) - contract ψ D (0, w) =
          (contract ψ D ((t : ZMod p) + 1, w) - contract ψ D ((t : ZMod p), w)) +
            (contract ψ D ((t : ZMod p), w) - contract ψ D (0, w)) := by
        push_cast; ring
      rw [e]
      exact dvd_add (step _ w) ih
  have := hind a.val
  rwa [ZMod.natCast_zmod_val] at this

end Bridge

/-! ### The rule on a quotient -/

section Rule

variable {p r : ℕ} [hp : Fact p.Prime] [NeZero r]
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- **Rule T on a quotient.** `ψ : G →+ ZMod p × ZMod r` onto with fibres `c`, `n = k − λ`,
`r ∤ n`, a unit `t` with `r t ≡ r`, `t ≢ 1 (mod r)`, Tan's hypothesis (`TanOK`), the contraction
congruent mod `q` along `ZMod p` (`hcong`), `2c < q (B + 1)`, `q² M = n`: no SDS when the search
on the orbits of `t` finds no channel. -/
theorem not_hasSDS_quot {k n c q M B t : ℕ} {lam : ℤ} {reps lab : List ℕ} (hr : r.Prime)
    (hpr : p ≠ r) (ψ : G →+ ZMod p × ZMod r) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * (p * r)) (hn : (k : ℤ) - lam = n) (hn0 : 0 < n)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r) (htan : TanOK (p * r) t n)
    (ht1 : (t : ZMod r) ≠ 1) (hq0 : 0 < q) (hqB : 2 * c < q * (B + 1)) (hM : q ^ 2 * M = n)
    (hcong : ∀ D : G → SignType, IsSDS k lam D →
      ∀ w a, (q : ℤ) ∣ contract ψ D (a, w) - contract ψ D (0, w))
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) :
    ¬ HasSDS G k lam := by
  rintro ⟨D, hD⟩
  have hnpos : 0 < (k : ℤ) - lam := by rw [hn]; exact_mod_cast hn0
  have hcard' : Fintype.card G = c * Fintype.card (ZMod p × ZMod r) := by
    rw [hcard]; simp [ZMod.card]
  obtain ⟨g', hg'⟩ := quot_shift hD hr hpr ψ hψ hcard hnpos hnr t ht hT fun q hq' hqn => by
    have hqn' : q ∣ n := by
      rw [hn] at hqn
      exact_mod_cast hqn
    exact htan.spec hn0 hq' hqn'
  set ℓ : ZMod r → ZMod p → ℤ := fun w a => contract ψ D (a, w) with hℓ
  have hA : ∀ g s, ∑ w, corr (ℓ w) (ℓ (w + g)) s =
      (if g = 0 ∧ s = 0 then (n : ℤ) else 0) + lam * c := by
    intro g s
    have hsum : ∑ w, corr (ℓ w) (ℓ (w + g)) s = ∑ h : ZMod p × ZMod r,
        contract ψ D h * contract ψ D (h + (s, g)) := by
      rw [Fintype.sum_prod_type, sum_comm]
      rfl
    rw [hsum]
    by_cases h0 : g = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h0
      have := hD.contract_sq ψ
      rw [card_fibre_eq hψ hcard'] at this
      simp only [Prod.mk_zero_zero, add_zero, this, and_self, ↓reduceIte]
      rw [Nat.cast_sub (one_le_of_card hcard'), ← hn]
      push_cast
      ring
    · rw [hD.contract_autocorr _ _ (fun h => h0 ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩),
        card_fibre_eq hψ hcard']
      simp only [h0, ↓reduceIte]
      ring
  have hb : ∀ w a, |ℓ w a| ≤ c := fun w a => by
    have := abs_contract_le ψ D (a, w)
    rwa [card_fibre_eq hψ hcard'] at this
  exact false_of_shift_c hr ℓ hq0 hqB (N := (n : ℤ)) (μ := lam * c) (by exact_mod_cast hM) hb
    (hcong D hD) hA ht1 g' hg' hlab hs

/-- Rule T on a quotient, `p` self-conjugate on `ZMod r` (`p^i ≡ −1`): Ma's step gives `q = p`. -/
theorem not_hasSDS_quot_sc {k n c i M B t : ℕ} {lam : ℤ} {reps lab : List ℕ} (hr : r.Prime)
    (hpr : p ≠ r) (ψ : G →+ ZMod p × ZMod r) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * (p * r)) (hn : (k : ℤ) - lam = n) (hn0 : 0 < n)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r) (htan : TanOK (p * r) t n)
    (ht1 : (t : ZMod r) ≠ 1) (hi : 0 < i) (hc : ∀ x : ZMod r, p ^ i • x = -x)
    (hcert : CycloFacts p 1) (hqB : 2 * c < p * (B + 1)) (hM : p ^ 2 * M = n)
    (hlab : LabOK r t reps lab) (hs : SearchOK p r M B reps lab) :
    ¬ HasSDS G k lam :=
  not_hasSDS_quot hr hpr ψ hψ hcard hn hn0 hnr ht hT htan ht1 hp.out.pos hqB hM
    (fun D hD w a => quot_congr hD ψ hψ hcard ⟨M, by rw [hn, ← hM]; push_cast; ring⟩ hi hc
      hcert w a) hlab hs

end Rule

/-! ### Row maps -/

/-- The row map `ZMod m → ZMod (p r) ≃ ZMod p × ZMod r` (`p r ∣ m`). -/
def cycMap {m p r : ℕ} (hd : p * r ∣ m) (h : Nat.Coprime p r) : ZMod m →+ ZMod p × ZMod r :=
  (ZMod.chineseRemainder h).toRingHom.toAddMonoidHom.comp
    (ZMod.castHom hd (ZMod (p * r))).toAddMonoidHom

theorem cycMap_surjective {m p r : ℕ} (hd : p * r ∣ m) (h : Nat.Coprime p r) :
    Function.Surjective (cycMap hd h) :=
  (ZMod.chineseRemainder h).surjective.comp (ZMod.ringHom_surjective _)

end RuleTQuot

end SignedDifferenceSets
