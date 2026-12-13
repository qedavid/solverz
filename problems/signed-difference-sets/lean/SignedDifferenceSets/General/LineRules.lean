module

public import SignedDifferenceSets.LineBlocks
public import SignedDifferenceSets.CosetOwnership
public import SignedDifferenceSets.RuleD
public import SignedDifferenceSets.RuleDJoint
public import SignedDifferenceSets.RuleDVec
public import SignedDifferenceSets.RuleT
public import SignedDifferenceSets.RuleTQuot
public import SignedDifferenceSets.KroneckerExempt
public import SignedDifferenceSets.General.Ma

/-!
# P2, general form: the line rules without `CycloFacts p 1`

The theorems behind thm. lineblocks (main part), prop. ownership, prop. ruleD and prop. ruleT
take `CycloFacts p 1`, which holds for every prime `p` (`cycloFacts_one`, from `cycloFacts_pow`).
Each theorem here is the one of the same name without the root `General.`, with it discharged:

- `LineBlocks.IsSDS.fibreTypes` (thm. lineblocks, C64);
- `CosetOwnership.not_hasSDS_pigeon`, `CosetOwnership.not_hasSDS_of_not_dvd` (prop. ownership,
  C75);
- `RuleD.not_hasSDS`, `RuleD.not_hasSDS_joint`, `RuleD.not_hasSDS_vec` (prop. ruleD, C85);
- `RuleT.not_hasSDS_sc`, `RuleTQuot.not_hasSDS_quot_sc`, `KroneckerExempt.not_hasSDS_sc_exempt`
  (prop. ruleT, C79, C83, C86).
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.General

/-- Condition (C) for `r = 1 = p^0`. -/
theorem cycloFacts_one {p : ℕ} (hp : p.Prime) : CycloFacts p 1 := by
  have h := cycloFacts_pow hp 0
  rwa [pow_zero] at h

/-! ### Thm. lineblocks, main part -/

/-- Thm. lineblocks (C64), main part: the fibre types of an SDS with `n = q²` under `q + 1`
classes with `r = 1` and bracket `q² [y = 0]` on `ker ρ`. -/
theorem LineBlocks.IsSDS.fibreTypes {G V : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup V] [Fintype V] [DecidableEq V] {q k i : ℕ} {lam : ℤ} [hq : Fact q.Prime]
    (hodd : q % 2 = 1) {D : G → SignType} (hD : IsSDS k lam D)
    (hn : (k : ℤ) - lam = (q : ℤ) ^ (2 * 1)) (hi : 0 < i) (hc : ∀ x : V, q ^ i • x = -x)
    (cls : Fin (q + 1) → FibreBlock.Cls G V q) (hr : ∀ j, (cls j).r = 1)
    (hψ : ∀ j, Function.Surjective (cls j).ψ) (ρ : G →+ V) (hρ : ∀ j y, ((cls j).ψ y).2 = ρ y)
    (hρs : Function.Surjective ρ)
    (hId : ∀ y, ρ y = 0 → FibreBlock.bracket cls y = ((q : ℤ) * q) * if y = 0 then 1 else 0)
    (hcard : Fintype.card G = q * q * Fintype.card V) :
    ∃ Δ : V → ℤ, ∃ a b : V → ℕ,
      (∀ c, _root_.SignedDifferenceSets.LineBlocks.TypeOk q (Δ c) (a c) (b c)) ∧
      ∑ c, (a c + b c) = q + 1 ∧
      (k : ℤ) = ∑ c, _root_.SignedDifferenceSets.LineBlocks.kOf q (Δ c) (a c + b c) ∧
      ∀ c, contract ρ D c = q * Δ c :=
  _root_.SignedDifferenceSets.LineBlocks.IsSDS.fibreTypes hodd hD hn hi hc cls hr
    (cycloFacts_one hq.out) hψ ρ hρ hρs hId hcard

/-! ### Prop. ownership -/

/-- Prop. ownership (C75), the pigeonhole on the owners. -/
theorem CosetOwnership.not_hasSDS_pigeon {p : ℕ} [hp : Fact p.Prime] {W : Type} [AddCommGroup W]
    [Fintype W] [DecidableEq W] {k i n' : ℕ} {lam : ℤ} (hn : (k : ℤ) - lam = p ^ 2 * n')
    (hn' : 0 < n') (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hsc : _root_.SignedDifferenceSets.CosetOwnership.SupportCert p n' W)
    (hloc : _root_.SignedDifferenceSets.CosetOwnership.LocalOk p n'
      (_root_.SignedDifferenceSets.CosetOwnership.BothSigns p))
    (hW : Fintype.card W < p + 1) : ¬ HasSDS ((ZMod p × ZMod p) × W) k lam :=
  _root_.SignedDifferenceSets.CosetOwnership.not_hasSDS_pigeon hn hn' hi hc
    (cycloFacts_one hp.out) hsc hloc hW

/-- Prop. ownership (C75), `p² ∤ k`. -/
theorem CosetOwnership.not_hasSDS_of_not_dvd {p : ℕ} [hp : Fact p.Prime] {W : Type}
    [AddCommGroup W] [Fintype W] [DecidableEq W] {k i n' : ℕ} {lam : ℤ}
    (hn : (k : ℤ) - lam = p ^ 2 * n') (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hsc : _root_.SignedDifferenceSets.CosetOwnership.SupportCert p n' W)
    (hloc : _root_.SignedDifferenceSets.CosetOwnership.LocalOk p n'
      (_root_.SignedDifferenceSets.CosetOwnership.AllSigns p)) (hk : ¬ p ^ 2 ∣ k) :
    ¬ HasSDS ((ZMod p × ZMod p) × W) k lam :=
  _root_.SignedDifferenceSets.CosetOwnership.not_hasSDS_of_not_dvd hn hi hc
    (cycloFacts_one hp.out) hsc hloc hk

/-! ### Prop. ruleD -/

/-- Prop. ruleD (C85): no SDS when `ruleDCheck` holds. -/
theorem RuleD.not_hasSDS {p : ℕ} [hp : Fact p.Prime] {W : Type} [AddCommGroup W] [Fintype W]
    {k : ℕ} {lam : ℤ} {m : ℕ} {s C : ℤ}
    (hn : (k : ℤ) - lam = p ^ 2 * m ^ 2) (hm0 : 0 < m) (hpm : ¬ (p : ℤ) ∣ m) {i : ℕ}
    (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hscW : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : W, r ^ i • x = -x)
    (hcopW : IsCoprime (Fintype.card W : ℤ) ((p : ℤ) * m))
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    (hW : 2 ≤ Fintype.card W)
    (hchk : _root_.SignedDifferenceSets.RuleD.ruleDCheck p m (Fintype.card W) k lam s C = true) :
    ¬ HasSDS ((ZMod p × ZMod p) × W) k lam := by
  classical
  exact _root_.SignedDifferenceSets.RuleD.not_hasSDS hn hm0 hpm hi hc (cycloFacts_one hp.out) hscW
    hcopW hscP hW hchk

/-- Prop. ruleD (C85), the joined columns: no SDS when `jointCheck` holds. -/
theorem RuleD.not_hasSDS_joint {p : ℕ} [hp : Fact p.Prime] {W : Type} [AddCommGroup W]
    [Fintype W] {k : ℕ} {lam : ℤ} {m : ℕ} {s C : ℤ}
    (hn : (k : ℤ) - lam = p ^ 2 * m ^ 2) (hm0 : 0 < m) (hpm : ¬ (p : ℤ) ∣ m) {i : ℕ}
    (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hscW : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : W, r ^ i • x = -x)
    (hcopW : IsCoprime (Fintype.card W : ℤ) ((p : ℤ) * m))
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    (hW : 2 ≤ Fintype.card W)
    (hchk : _root_.SignedDifferenceSets.RuleD.jointCheck p m (Fintype.card W) k lam s C = true) :
    ¬ HasSDS ((ZMod p × ZMod p) × W) k lam :=
  _root_.SignedDifferenceSets.RuleD.not_hasSDS_joint hn hm0 hpm hi hc (cycloFacts_one hp.out)
    hscW hcopW hscP hW hchk

/-- Prop. ruleD (C85), the enumerated contraction on `W = ZMod N`: no SDS when `vecCheck`
holds. -/
theorem RuleD.not_hasSDS_vec {p N : ℕ} [NeZero N] {k : ℕ} {lam : ℤ} {m : ℕ} {s C Q : ℤ}
    [hp : Fact p.Prime] (hn : (k : ℤ) - lam = p ^ 2 * m ^ 2) (hm0 : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) {i : ℕ} (hi : 0 < i) (hc : ∀ x : ZMod N, p ^ i • x = -x)
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    (hchk : _root_.SignedDifferenceSets.RuleD.vecCheck p m N k lam s C Q = true) :
    ¬ HasSDS ((ZMod p × ZMod p) × ZMod N) k lam :=
  _root_.SignedDifferenceSets.RuleD.not_hasSDS_vec hn hm0 hpm hi hc (cycloFacts_one hp.out)
    hscP hchk

/-! ### Prop. ruleT -/

/-- Prop. ruleT (C79): no channel on `ℤ_p × ℤ_r`, `p` self-conjugate mod `r` (`q = p`, `B = 2`). -/
theorem RuleT.not_hasSDS_sc {p r : ℕ} [hp : Fact p.Prime] [NeZero r] {k n' i M t : ℕ} {lam : ℤ}
    {reps lab : List ℕ} (hr : r.Prime) (hpr : p ≠ r) (hn : (k : ℤ) - lam = p ^ 2 * n')
    (hn' : 0 < n') (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r)
    (htan : _root_.SignedDifferenceSets.RuleT.TanOK (p * r) t (p ^ 2 * n'))
    (ht1 : (t : ZMod r) ≠ 1) (hi : 0 < i) (hc : ∀ x : ZMod r, p ^ i • x = -x) (hM : M = n')
    (hlab : _root_.SignedDifferenceSets.RuleT.LabOK r t reps lab)
    (hs : _root_.SignedDifferenceSets.RuleT.SearchOK p r M 2 reps lab) :
    ¬ HasSDS ((ZMod p × ZMod p) × ZMod r) k lam :=
  _root_.SignedDifferenceSets.RuleT.not_hasSDS_sc hr hpr hn hn' hnr ht hT htan ht1 hi hc
    (cycloFacts_one hp.out) hM hlab hs

/-- Prop. ruleT (C83) on a quotient `ℤ_p × ℤ_r` with fibres `c`, `p` self-conjugate mod `r`. -/
theorem RuleTQuot.not_hasSDS_quot_sc {p r : ℕ} [hp : Fact p.Prime] [NeZero r] {G : Type}
    [AddCommGroup G] [Fintype G] {k n c i M B t : ℕ} {lam : ℤ} {reps lab : List ℕ}
    (hr : r.Prime) (hpr : p ≠ r) (ψ : G →+ ZMod p × ZMod r) (hψ : Function.Surjective ψ)
    (hcard : Fintype.card G = c * (p * r)) (hn : (k : ℤ) - lam = n) (hn0 : 0 < n)
    (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam) (ht : Nat.Coprime t (p * r))
    (hT : (r : ZMod (p * r)) * t = r) (htan : _root_.SignedDifferenceSets.RuleT.TanOK (p * r) t n)
    (ht1 : (t : ZMod r) ≠ 1) (hi : 0 < i) (hc : ∀ x : ZMod r, p ^ i • x = -x)
    (hqB : 2 * c < p * (B + 1)) (hM : p ^ 2 * M = n)
    (hlab : _root_.SignedDifferenceSets.RuleT.LabOK r t reps lab)
    (hs : _root_.SignedDifferenceSets.RuleT.SearchOK p r M B reps lab) :
    ¬ HasSDS G k lam :=
  _root_.SignedDifferenceSets.RuleTQuot.not_hasSDS_quot_sc hr hpr ψ hψ hcard hn hn0 hnr ht hT htan
    ht1 hi hc (cycloFacts_one hp.out) hqB hM hlab hs

/-- Prop. ruleT (C86), the exemption: `RuleT.not_hasSDS_sc` with `ExemptOK` for `TanOK`. -/
theorem KroneckerExempt.not_hasSDS_sc_exempt {p r : ℕ} [hp : Fact p.Prime] [NeZero r] {k : ℕ}
    {lam : ℤ} {n' i M t : ℕ} {reps lab : List ℕ} (hr : r.Prime) (hpr : p ≠ r)
    (hn : (k : ℤ) - lam = p ^ 2 * n') (hn' : 0 < n') (hnr : ¬ (r : ℤ) ∣ (k : ℤ) - lam)
    (ht : Nat.Coprime t (p * r)) (hT : (r : ZMod (p * r)) * t = r)
    (htan : _root_.SignedDifferenceSets.KroneckerExempt.ExemptOK (p * r) t (p ^ 2 * n'))
    (ht1 : (t : ZMod r) ≠ 1) (hi : 0 < i) (hc : ∀ x : ZMod r, p ^ i • x = -x) (hM : M = n')
    (hlab : _root_.SignedDifferenceSets.RuleT.LabOK r t reps lab)
    (hs : _root_.SignedDifferenceSets.RuleT.SearchOK p r M 2 reps lab) :
    ¬ HasSDS ((ZMod p × ZMod p) × ZMod r) k lam :=
  _root_.SignedDifferenceSets.KroneckerExempt.not_hasSDS_sc_exempt hr hpr hn hn' hnr ht hT htan
    ht1 hi hc (cycloFacts_one hp.out) hM hlab hs

end SignedDifferenceSets.General
