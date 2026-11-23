module

public import SignedDifferenceSets.RuleTQuot
public import SignedDifferenceSets.CosetSearchCongr
public import SignedDifferenceSets.MaDescentFull
public import SignedDifferenceSets.MultiplierWitt

/-!
# The centre dichotomy (join ideator Angle 2, review R84)

`ψ : G →+ ZMod p × ZMod r` onto (fibres `c`), `F` the contraction, `F_V` its contraction to
`ZMod r`, `t ≡ 1 (mod p)` meeting Tan's hypothesis (C77) and a multiplier of `ZMod r` (C10),
`t ≢ 1 (mod r)`. C77 gives `F(a, t w) = F(a, w − g') + C(w)`, so `F_V(t w) = F_V(w − g') + p C(w)`;
C10 gives `F_V(t w) = F_V(w − g'')`. If `g' = g''` then `C = 0` and a translate of `F` is fixed
by `t` (case I); else `F_V` is constant mod `p` (case II, `dichotomy`), and then `p² ∣ n`
(`sq_dvd_of_const_mod`). Each case is closed by one coset search (A7, C10):
`not_hasSDS_dich` (case I on `ZMod p × ZMod r`, case II on `ZMod r` with the residue filter).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets

namespace CentreDichotomy

open RuleT RuleTQuot CosetSearch OrbitSearch ChannelMultiplier

/-! ### A coset search closes a fixed translate -/

section Search

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem demands_contract {k c : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (φ : G →+ H) (hφ : Function.Surjective φ) (hcard : Fintype.card G = c * Fintype.card H) :
    Demands c k lam (contract φ D) ∧ (k : ℤ) ≤ ∑ h, maxMarked c (contract φ D h) := by
  have hfib := card_fibre_eq hφ hcard
  have hc1 : 1 ≤ c := one_le_of_card hcard
  refine ⟨⟨fun h => ?_, ?_, fun g hg => ?_, hD.sum_abs_contract_le φ,
    hD.sum_abs_contract_parity φ⟩, ?_⟩
  · have := abs_contract_le φ D h
    rwa [hfib] at this
  · rw [hD.contract_sq φ, hfib 0, Nat.cast_sub hc1, Nat.cast_one]
  · rw [hD.contract_autocorr φ g hg, hfib]
  · rw [← hD.sum_marked φ]
    refine Finset.sum_le_sum fun h _ => marked_le_maxMarked _ D h ?_
    have := marked_le_card φ D h
    rw [hfib] at this
    exact_mod_cast this

omit [DecidableEq H] in
/-- The sum of a translate of the coset sums is `±s` (C1). -/
theorem sum_sq_eq {k c : ℕ} {lam s : ℤ} {a : H → ℤ} (hd : Demands c k lam a)
    (hss : s * s = k + lam * ((c * Fintype.card H : ℕ) - 1)) :
    (∑ h, a h) * (∑ h, a h) = s * s := by
  classical
  have hH1 : 1 ≤ Fintype.card H := Fintype.card_pos
  rw [sum_mul_sum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  simp only [add_zero]
  rw [hd.sq, Finset.sum_congr rfl fun g hg => hd.corr g (Finset.ne_of_mem_erase hg),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hss,
    nsmul_eq_mul, Nat.cast_sub hH1]
  push_cast
  ring

/-- **A7 on a fixed translate.** If a translate of the coset sums along `φ` is fixed by
`x ↦ t x` and `cosetCheck` holds for the sum `s` (`s² = k + λ (v − 1)`), there is no SDS. -/
theorem false_of_fixed [Indexed H] {k c t : ℕ} {lam s : ℤ} {D : G → SignType}
    (hD : IsSDS k lam D) (φ : G →+ H) (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card H)
    (hss : s * s = k + lam * ((c * Fintype.card H : ℕ) - 1)) (b : H)
    (hfix : ∀ x, contract φ D (t • x + b) = contract φ D (x + b))
    (hchk : cosetCheck (Indexed.size H) (Indexed.addIdx H) c k lam t s = true) : False := by
  obtain ⟨hdem, hmm⟩ := demands_contract hD φ hφ hcard
  set a := contract φ D
  let a' : H → ℤ := fun h => a (h + b)
  have hda : Demands c k lam a' := hdem.translate b
  have hma : (k : ℤ) ≤ ∑ h, maxMarked c (a' h) := by
    rw [Fintype.sum_equiv (Equiv.addRight b) (fun h => maxMarked c (a' h))
      (fun u => maxMarked c (a u)) fun _ => rfl]
    exact hmm
  rcases mul_self_eq_mul_self_iff.1 (sum_sq_eq hda hss) with h1 | h1
  · exact false_of_cosetCheck hchk hda hma hfix h1
  · have hna : ∀ x, -a' (t • x) = -a' x := fun x => by simp only [a', hfix]
    have hns : ∑ h, -a' h = s := by rw [Finset.sum_neg_distrib, h1, neg_neg]
    exact false_of_cosetCheck hchk hda.neg (by simpa only [maxMarked_neg] using hma) hna hns

/-- `false_of_fixed` with coset sums congruent mod `q` and the filtered search for every
residue. -/
theorem false_of_fixedR [Indexed H] {k c t q : ℕ} {lam s : ℤ} {D : G → SignType}
    (hD : IsSDS k lam D) (φ : G →+ H) (hφ : Function.Surjective φ)
    (hcard : Fintype.card G = c * Fintype.card H)
    (hss : s * s = k + lam * ((c * Fintype.card H : ℕ) - 1)) (b : H)
    (hfix : ∀ x, contract φ D (t • x + b) = contract φ D (x + b)) (hq : 0 < q)
    (hcong : ∀ x y, contract φ D x ≡ contract φ D y [ZMOD q])
    (hchk : ∀ res < q, cosetCheckR (Indexed.size H) (Indexed.addIdx H) c k lam t s q res = true) :
    False := by
  obtain ⟨hdem, hmm⟩ := demands_contract hD φ hφ hcard
  set a := contract φ D
  let a' : H → ℤ := fun h => a (h + b)
  have hda : Demands c k lam a' := hdem.translate b
  have hma : (k : ℤ) ≤ ∑ h, maxMarked c (a' h) := by
    rw [Fintype.sum_equiv (Equiv.addRight b) (fun h => maxMarked c (a' h))
      (fun u => maxMarked c (a u)) fun _ => rfl]
    exact hmm
  rcases mul_self_eq_mul_self_iff.1 (sum_sq_eq hda hss) with h1 | h1
  · refine false_of_cosetCheckR (hchk (shiftVal c (a' 0) % q) (Nat.mod_lt _ hq)) hda hma hfix h1
      fun x => ?_
    exact shiftVal_mod_eq (hda.bound x) (hda.bound 0) (hcong _ _)
  · have hna : ∀ x, -a' (t • x) = -a' x := fun x => by simp only [a', hfix]
    have hns : ∑ h, -a' h = s := by rw [Finset.sum_neg_distrib, h1, neg_neg]
    refine false_of_cosetCheckR (hchk (shiftVal c (-a' 0) % q) (Nat.mod_lt _ hq)) hda.neg
      (by simpa only [maxMarked_neg] using hma) hna hns fun x => ?_
    exact shiftVal_mod_eq (hda.neg.bound x) (hda.neg.bound 0) (hcong _ _).neg

end Search

/-! ### The dichotomy -/

section Dichotomy

variable {p r : ℕ} [hp : Fact p.Prime] [NeZero r]
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- `F_V`: the contraction to `ZMod r`. -/
def contractV (ψ : G →+ ZMod p × ZMod r) (D : G → SignType) : ZMod r → ℤ :=
  contract ((AddMonoidHom.snd (ZMod p) (ZMod r)).comp ψ) D

theorem contractV_eq (ψ : G →+ ZMod p × ZMod r) (D : G → SignType) (w : ZMod r) :
    contractV ψ D w = ∑ a : ZMod p, contract ψ D (a, w) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [contractV, contract_comp, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single w (fun y hy => by simp [hy])]
  simp

omit [NeZero r] in
/-- C77 on a quotient with its periodic part: `F(a, t w) = F(a, w − g') + C(w)`. -/
theorem quot_shift_full {k c : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (hr : r.Prime) (hpr : p ≠ r) (ψ : G →+ ZMod p × ZMod r) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * (p * r)) (hn : 0 < (k : ℤ) - lam)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (t : ℕ) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ p * r ∧ t % (p * r) ≡ q ^ e [MOD (p * r) / q ^ a]) :
    ∃ g' : ZMod r, ∃ C : ZMod r → ℤ, ∀ w a,
      contract ψ D (a, (t : ZMod r) * w) = contract ψ D (a, w - g') + C w := by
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
  have hCi : ∀ (i : ℕ) (y : ZMod (p * r)), C (y + (i : ZMod (p * r)) * r) = C y := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih =>
      intro y
      rw [show y + ((i + 1 : ℕ) : ZMod (p * r)) * r = (y + (i : ZMod (p * r)) * r) + r by
        push_cast; ring, hC, ih]
  refine ⟨(e g).2, fun w => C (e.symm (0, w)), fun w a => ?_⟩
  set i : ℕ := (a * (r : ZMod p)⁻¹).val
  have hi : (i : ZMod p) * r = a := by
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  set x := e.symm (a, w)
  have ex : e x = (a, w) := e.apply_symm_apply _
  have hx : x = e.symm (0, w) + (i : ZMod (p * r)) * r := by
    apply e.injective
    rw [ex, map_add, map_mul, hnat, her, e.apply_symm_apply]
    ext <;> simp [hi]
  have h := hsh x
  rw [contract_quotMap, contract_quotMap] at h
  have e1 : e ((T : ZMod (p * r)) * x) = (a, (t : ZMod r) * w) := by
    rw [map_mul, hTv, hnat, ex]
    ext <;> simp [ht1]
  have e2 : e (x - g) = (a, w - (e g).2) := by
    rw [map_sub, ex]
    ext <;> simp [hg1]
  rw [e1, e2, hx, hCi] at h
  exact h

omit hp in
/-- Constant mod `p` along a nonzero step of `ZMod r`, `r` prime: constant mod `p`. -/
theorem const_mod_of_step (hr : r.Prime) (f : ZMod r → ℤ) {δ : ZMod r} (hδ : δ ≠ 0)
    (h : ∀ y, (p : ℤ) ∣ f (y + δ) - f y) (w : ZMod r) : (p : ℤ) ∣ f w - f 0 := by
  have : Fact r.Prime := ⟨hr⟩
  have hn : ∀ n : ℕ, (p : ℤ) ∣ f (n • δ) - f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : f ((n + 1) • δ) - f 0 = (f (n • δ + δ) - f (n • δ)) + (f (n • δ) - f 0) := by
        rw [succ_nsmul]; ring
      rw [e]
      exact dvd_add (h _) ih
  have := hn (w * δ⁻¹).val
  rwa [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hδ, mul_one] at this

omit hp in
/-- Case II forces `p² ∣ n`: `F_V = F_V(0) + p E` turns the autocorrelation gap `n` into
`p²` times that of `E`. -/
theorem sq_dvd_of_const_mod (hr : r.Prime) (f : ZMod r → ℤ) {n μ : ℤ}
    (hA : ∀ h, ∑ w, f w * f (w + h) = (if h = 0 then n else 0) + μ)
    (hc : ∀ w, (p : ℤ) ∣ f w - f 0) : (p : ℤ) ^ 2 ∣ n := by
  have : Fact r.Prime := ⟨hr⟩
  set E : ZMod r → ℤ := fun w => (f w - f 0) / p with hE
  have hfE : ∀ w, f w = f 0 + p * E w := fun w => by
    simp only [hE]; rw [Int.mul_ediv_cancel' (hc w)]; ring
  have key : ∀ h, ∑ w, f w * f (w + h) =
      r * f 0 ^ 2 + 2 * p * f 0 * ∑ w, E w + p ^ 2 * ∑ w, E w * E (w + h) := by
    intro h
    have hs : ∑ w, E (w + h) = ∑ w, E w :=
      Fintype.sum_equiv (Equiv.addRight h) _ _ fun _ => rfl
    have e : ∀ w, f w * f (w + h) =
        f 0 ^ 2 + p * f 0 * E w + p * f 0 * E (w + h) + p ^ 2 * (E w * E (w + h)) :=
      fun w => by rw [hfE w, hfE (w + h)]; ring
    simp only [e, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have : Fact (1 < r) := ⟨hr.one_lt⟩
  have h0 := hA 0
  have h1 := hA 1
  rw [key] at h0 h1
  simp only [↓reduceIte, one_ne_zero, add_zero] at h0 h1
  exact ⟨∑ w, E w * E w - ∑ w, E w * E (w + 1), by linear_combination h1 - h0⟩

/-- **The centre dichotomy.** Under C77's hypotheses, with `t` also a multiplier of `ZMod r`
(C10) and `t ≢ 1 (mod r)`: a translate of `F` along `ZMod r` is fixed by `t`, or `F_V` is
constant mod `p`. -/
theorem dichotomy {k c : ℕ} {lam : ℤ} {D : G → SignType} (hD : IsSDS k lam D)
    (hr : r.Prime) (hpr : p ≠ r) (ψ : G →+ ZMod p × ZMod r) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * (p * r)) (hn : 0 < (k : ℤ) - lam)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (t : ℕ) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r)
    (hq : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ a e : ℕ, q ^ a ∣ p * r ∧ t % (p * r) ≡ q ^ e [MOD (p * r) / q ^ a])
    (hmul : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (k : ℤ) - lam →
      ∃ f : ℕ, ∀ x : ZMod r, t • x = q ^ f • x)
    (ht1 : (t : ZMod r) ≠ 1) :
    (∃ z : ZMod r, ∀ a w, contract ψ D (a, (t : ZMod r) * w + z) = contract ψ D (a, w + z)) ∨
      ∀ w, (p : ℤ) ∣ contractV ψ D w - contractV ψ D 0 := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨g', C, hsh⟩ := quot_shift_full hD hr hpr ψ hψ hcard hn hnr t ht hT hq
  have hsurjV : Function.Surjective ((AddMonoidHom.snd (ZMod p) (ZMod r)).comp ψ) :=
    Prod.snd_surjective.comp hψ
  have hcardV : Fintype.card G = (c * p) * Fintype.card (ZMod r) := by
    rw [hcard, ZMod.card]; ring
  have hcopV : IsCoprime (Fintype.card (ZMod r) : ℤ) ((k : ℤ) - lam) := by
    rw [ZMod.card]
    exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hr)).2 hnr
  obtain ⟨b, hb⟩ := hD.exists_translate_fixed_contract' _ hsurjV hcardV hn.ne' hcopV
  have htr : Nat.Coprime t (Fintype.card (ZMod r)) := by
    rw [ZMod.card]; exact Nat.Coprime.coprime_dvd_right (dvd_mul_left r p) ht
  have hfix := hb t htr hmul
  set u : ZMod r := (t : ZMod r) with hu
  have hu0 : u ≠ 0 := by
    rw [hu, Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.Coprime.coprime_dvd_right (dvd_mul_left r p) ht
    rw [Nat.Coprime, Nat.gcd_eq_right hd] at this
    exact hr.one_lt.ne' this
  set FV := contractV ψ D with hFV
  have h4 : ∀ w, FV (u * w) = FV (w - g') + p * C w := by
    intro w
    simp only [hFV, contractV_eq, hsh, sum_add_distrib, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul]
  set β : ZMod r := u⁻¹ * b with hβ
  have h5 : ∀ w, FV (u * w) = FV (w - β + b) := by
    intro w
    have := hfix (w - β)
    rw [nsmul_eq_mul] at this
    change FV _ = FV _ at this
    rw [← this]
    congr 1
    rw [hβ, mul_sub, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
    ring
  by_cases hδ : b - β + g' = 0
  · left
    have hC0 : ∀ w, C w = 0 := by
      intro w
      have e := (h5 w).symm.trans (h4 w)
      rw [show w - β + b = w - g' by linear_combination hδ] at e
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      exact (mul_eq_zero.1 (by linarith : (p : ℤ) * C w = 0)).resolve_left hp0
    have hu1 : u - 1 ≠ 0 := sub_ne_zero.2 ht1
    set z : ZMod r := -(u * g') * (u - 1)⁻¹ with hzdef
    have hz : (u - 1) * z = -(u * g') := by
      rw [hzdef, show (u - 1) * (-(u * g') * (u - 1)⁻¹) = -(u * g') * ((u - 1) * (u - 1)⁻¹) by
        ring, mul_inv_cancel₀ hu1, mul_one]
    refine ⟨z, fun a w => ?_⟩
    have h := hsh (w + z + g') a
    rw [hC0, add_zero, show u * (w + z + g') = u * w + z by linear_combination hz,
      show w + z + g' - g' = w + z by ring] at h
    exact h
  · right
    refine const_mod_of_step hr FV hδ fun y => ?_
    have e := (h5 (y + g')).symm.trans (h4 (y + g'))
    rw [show y + g' - β + b = y + (b - β + g') by ring, show y + g' - g' = y by ring] at e
    exact ⟨C (y + g'), by rw [e]; ring⟩

end Dichotomy

/-! ### The rule -/

/-- `t` acts on `ZMod r` as a power of every prime `q ∣ n`, by trial division. -/
def MultOK (r t n : ℕ) : Prop :=
  ∀ q ∈ List.range (n + 1), n % q = 0 → IsPrimeTD q → ∃ f ∈ List.range r, t % r = q ^ f % r

instance (r t n : ℕ) : Decidable (MultOK r t n) := by unfold MultOK; infer_instance

theorem MultOK.spec {r t n : ℕ} (h : MultOK r t n) (hn : 0 < n) {q : ℕ} (hq : q.Prime)
    (hqn : q ∣ n) : ∃ f : ℕ, ∀ x : ZMod r, t • x = q ^ f • x := by
  obtain ⟨f, -, hf⟩ := h q (List.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hn hqn)))
    (Nat.mod_eq_zero_of_dvd hqn) (isPrimeTD_of_prime hq)
  refine ⟨f, fun x => ?_⟩
  rw [nsmul_eq_mul, nsmul_eq_mul, (ZMod.natCast_eq_natCast_iff' t (q ^ f) r).2 hf]

section Rule

variable {p r : ℕ} [hp : Fact p.Prime] [NeZero r]
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- **The dichotomy rule.** `ψ : G →+ ZMod p × ZMod r` onto with fibres `c`, `n = k − λ`, `r ∤ n`,
`s² = k + λ (v − 1)`, `t` as in `dichotomy` (`TanOK`, `MultOK`). No SDS when the coset search on
`ZMod p × ZMod r` (fibres `c`, multiplier `t`) is empty (case I) and either `p² ∤ n` or the
filtered search on `ZMod r` (fibres `p c`, a multiplier `t₂`, every residue mod `p`) is empty
(case II). -/
theorem not_hasSDS_dich {k n c t t₂ : ℕ} {lam s : ℤ} (hr : r.Prime) (hpr : p ≠ r)
    (ψ : G →+ ZMod p × ZMod r) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * (p * r)) (hn : (k : ℤ) - lam = n) (hn0 : 0 < n)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r) (htan : TanOK (p * r) t n) (hmul : MultOK r t n)
    (ht1 : (t : ZMod r) ≠ 1) (hss : s * s = k + lam * ((c * (p * r) : ℕ) - 1))
    (hI : cosetCheck (Indexed.size (ZMod p × ZMod r)) (Indexed.addIdx (ZMod p × ZMod r)) c k lam
      t s = true)
    (hII : n % p ^ 2 ≠ 0 ∨ (MultOK r t₂ n ∧ Nat.Coprime t₂ r ∧
      ∀ res < p, cosetCheckR (Indexed.size (ZMod r)) (Indexed.addIdx (ZMod r)) (c * p) k lam t₂
        s p res = true)) :
    ¬ HasSDS G k lam := by
  rintro ⟨D, hD⟩
  have : Fact r.Prime := ⟨hr⟩
  have hnpos : 0 < (k : ℤ) - lam := by rw [hn]; exact_mod_cast hn0
  have hcast : ∀ q : ℕ, (q : ℤ) ∣ (k : ℤ) - lam → q ∣ n := fun q hqn => by
    rw [hn] at hqn; exact_mod_cast hqn
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp.out hr).2 hpr
  rcases dichotomy hD hr hpr ψ hψ hcard hnpos hnr t ht hT
    (fun q hq hqn => htan.spec hn0 hq (hcast q hqn))
    (fun q hq hqn => hmul.spec hn0 hq (hcast q hqn)) ht1 with ⟨z, hz⟩ | hII'
  · -- case I: the translate by `(0, z)` is fixed by `t` on `ZMod p × ZMod r`
    have hcardH : Fintype.card G = c * Fintype.card (ZMod p × ZMod r) := by
      rw [hcard]; simp [ZMod.card]
    have hrT : (r : ZMod (p * r)) * t = r := hT
    have ht1p : (t : ZMod p) = 1 := by
      have := congrArg (ZMod.castHom (dvd_mul_right p r) (ZMod p)) hrT
      simp only [map_mul, map_natCast] at this
      have hr0 : (r : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        exact hpr ((Nat.prime_dvd_prime_iff_eq hp.out hr).1 h)
      exact mul_left_cancel₀ hr0 (this.trans (mul_one _).symm)
    refine false_of_fixed hD ψ hψ hcardH (by rw [← hcardH, hcard]; exact hss) (0, z)
      (fun x => ?_) hI
    obtain ⟨a, w⟩ := x
    simp only [Prod.smul_mk, Prod.mk_add_mk, add_zero, nsmul_eq_mul, ht1p, one_mul]
    exact hz a w
  · -- case II: `F_V` constant mod `p`
    have hcardV : Fintype.card G = (c * p) * Fintype.card (ZMod r) := by
      rw [hcard, ZMod.card]; ring
    have hsurjV : Function.Surjective ((AddMonoidHom.snd (ZMod p) (ZMod r)).comp ψ) :=
      Prod.snd_surjective.comp hψ
    rcases hII with hnp | ⟨hmul₂, ht₂, hchk⟩
    · apply hnp
      have hfib := card_fibre_eq hsurjV hcardV
      have hc1 : 1 ≤ c * p := one_le_of_card hcardV
      have hdvd := sq_dvd_of_const_mod (p := p) hr (contractV ψ D) (n := n)
        (μ := lam * (c * p : ℕ)) (fun h => by
          by_cases h0 : h = 0
          · subst h0
            simp only [add_zero, ↓reduceIte, contractV]
            rw [hD.contract_sq, hfib 0, Nat.cast_sub hc1, ← hn]
            push_cast; ring
          · rw [contractV, hD.contract_autocorr _ h h0, hfib]
            simp [h0]) hII'
      exact Nat.mod_eq_zero_of_dvd (by exact_mod_cast hdvd)
    · have hcopV : IsCoprime (Fintype.card (ZMod r) : ℤ) ((k : ℤ) - lam) := by
        rw [ZMod.card]
        exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hr)).2 hnr
      obtain ⟨b, hb⟩ := hD.exists_translate_fixed_contract' _ hsurjV hcardV hnpos.ne' hcopV
      have hfix := hb t₂ (by rw [ZMod.card]; exact ht₂)
        fun q hq hqn => hmul₂.spec hn0 hq (hcast q hqn)
      refine false_of_fixedR hD _ hsurjV hcardV ?_ b hfix hp.out.pos (fun x y => ?_) hchk
      · rw [← hcardV, hcard]; exact hss
      · have h1 := hII' x
        have h2 := hII' y
        exact (Int.modEq_iff_dvd.2 h1).symm.trans (Int.modEq_iff_dvd.2 h2)

end Rule

end CentreDichotomy

end SignedDifferenceSets
