module

public import SignedDifferenceSets.SkewPds
public import SignedDifferenceSets.Answer.N14597

/-!
# Remark skewpds on O64: the (243, 121, 40) set is a skew Hadamard set minus a PDS

In `C₃⁵`, `Q = P ∪ −M` and `B = M ∪ −M` for O64's plus elements `P` and minus elements `M`
(R34 F5: Paley's skew Hadamard difference set of `GF(3⁵)` and the (243, 22, 1, 2) PDS of
Berlekamp, van Lint and Seidel). Checked here: `Q` is a skew Hadamard difference set with
`λ_Q = 60` (`isSkewHadamard_q`), `B` a PDS with `λ_B = 1`, `μ_B = 2` (`isPDS_b`), and
`Q − B` is O64 (`skewMinus_eq`). `isSDS_skewMinus` then gives O64 an SDS (243, 121, 40)
again (`isSDS_sds`), without O64's own shift checks; `params` gives `k = (v − 1)/2` and
`n = (v + (r − s)²)/4 = 81` at `r, s = 4, −5`.
-/

@[expose] public section

open scoped Pointwise

namespace SignedDifferenceSets.Tests.SkewPdsO64

/-- `C₃⁵`. -/
abbrev G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

set_option linter.style.longLine false in
/-- `Q = P ∪ −M` as bits over the element numbers of `Indexed`. -/
def qMask : ℕ := 0x2f08a8e0b26a9cf0b961136f9d0fd03b993195f9b55f4b7e0ce448203bfc2

set_option linter.style.longLine false in
/-- `B = M ∪ −M` as bits over the element numbers of `Indexed`. -/
def bMask : ℕ := 0x4000000063001120040200a82000000410040200000080000021001000

/-- Paley's skew Hadamard difference set. -/
def q : Finset G := Finset.univ.filter fun x => qMask.testBit (Indexed.equiv x) = true

/-- The Berlekamp–van Lint–Seidel PDS. -/
def b : Finset G := Finset.univ.filter fun x => bMask.testBit (Indexed.equiv x) = true

theorem mem_q (x : G) : x ∈ q ↔ qMask.testBit (Indexed.equiv x) = true := by simp [q]

theorem mem_b (x : G) : x ∈ b ↔ bMask.testBit (Indexed.equiv x) = true := by simp [b]

theorem skewInd_eq_ofMasks {S : Finset G} {M : ℕ}
    (hS : ∀ x, x ∈ S ↔ M.testBit (Indexed.equiv x) = true) (x : G) :
    skewInd S x = (ofMasks M 0 (Indexed.equiv x) : ℤ) := by
  unfold skewInd ofMasks
  by_cases h : M.testBit (Indexed.equiv x) = true <;> simp [hS, h]

/-! ### `Q`: skew, and a difference set with `λ = 60` -/

theorem q_skew_check : (∀ x : G, x ≠ 0 →
    (qMask.testBit (Indexed.equiv x) = true ↔ ¬ qMask.testBit (Indexed.equiv (-x)) = true)) ∧
    ¬ qMask.testBit (Indexed.equiv (0 : G)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem q_count : countOk G 121 qMask 0 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 0 to 39. -/
theorem q_shifts1 : allFrom (shiftOk G 60 qMask 0) 0 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 40 to 80. -/
theorem q_shifts2 : allFrom (shiftOk G 60 qMask 0) 40 41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 81 to 120. -/
theorem q_shifts3 : allFrom (shiftOk G 60 qMask 0) 81 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 121 to 161. -/
theorem q_shifts4 : allFrom (shiftOk G 60 qMask 0) 121 41 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 162 to 201. -/
theorem q_shifts5 : allFrom (shiftOk G 60 qMask 0) 162 40 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 202 to 242. -/
theorem q_shifts6 : allFrom (shiftOk G 60 qMask 0) 202 41 = true := by
  decide +kernel

/-- `Q`'s indicator is a difference set (243, 121, 60). -/
theorem q_isSDS : IsSDS 121 60 (fun x : G => ofMasks qMask 0 (Indexed.equiv x)) := by
  have h := q_shifts1
  have h := allFrom_append h q_shifts2
  have h := allFrom_append h q_shifts3
  have h := allFrom_append h q_shifts4
  have h := allFrom_append h q_shifts5
  have h := allFrom_append h q_shifts6
  exact isSDS_of_checkSplit q_count h

theorem isSkewHadamard_q : IsSkewHadamard q 60 := by
  obtain ⟨hskew, h0⟩ := q_skew_check
  have hq0 : (0 : G) ∉ q := by rw [mem_q]; exact h0
  refine ⟨Finset.disjoint_left.2 fun x hx hx' => ?_, ?_, fun g hg => ?_⟩
  · rw [Finset.mem_neg', mem_q] at hx'
    have hx0 : x ≠ 0 := by rintro rfl; exact hq0 hx
    exact ((hskew x hx0).1 ((mem_q x).1 hx)) hx'
  · ext x
    simp only [Finset.mem_union, Finset.mem_neg', Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [neg_zero, or_self, ne_eq, not_true_eq_false, iff_false]
      exact hq0
    · refine ⟨fun _ => hx0, fun _ => ?_⟩
      rw [mem_q, mem_q]
      by_cases h : qMask.testBit (Indexed.equiv x) = true
      · exact Or.inl h
      · by_contra h'
        exact h ((hskew x hx0).2 fun h'' => h' (Or.inr h''))
  · have h := q_isSDS.2 g hg
    rw [← Finset.sum_congr rfl fun x _ => by
      rw [← skewInd_eq_ofMasks mem_q, ← skewInd_eq_ofMasks mem_q]] at h
    rw [sum_skewInd_mul] at h
    exact_mod_cast h

/-! ### `B`: a PDS (243, 22, 1, 2) -/

/-- Shift `g` of a PDS check: `g = 0`, or the count is `λ` on `P` and `μ` off it. -/
def pdsOk (lam mu : ℤ) (P g : ℕ) : Bool :=
  g == 0 || sumTo (fun x => (ofMasks P 0 x : ℤ) * ofMasks P 0 (Indexed.addIdx G x g))
    (Indexed.size G) == if P.testBit g then lam else mu

theorem b_check :
    (∀ x : G, bMask.testBit (Indexed.equiv (-x)) = bMask.testBit (Indexed.equiv x)) ∧
    ¬ bMask.testBit (Indexed.equiv (0 : G)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 0 to 80. -/
theorem b_shifts1 : allFrom (pdsOk 1 2 bMask) 0 81 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 81 to 161. -/
theorem b_shifts2 : allFrom (pdsOk 1 2 bMask) 81 81 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 162 to 242. -/
theorem b_shifts3 : allFrom (pdsOk 1 2 bMask) 162 81 = true := by
  decide +kernel

theorem isPDS_b : IsPDS b 1 2 := by
  obtain ⟨hneg, h0⟩ := b_check
  have hall := allFrom_append (allFrom_append b_shifts1 b_shifts2) b_shifts3
  rw [allFrom_iff] at hall
  refine ⟨?_, by rw [mem_b]; exact h0, fun g hg => ?_⟩
  · ext x
    rw [Finset.mem_neg', mem_b, mem_b, hneg]
  · have hj := hall (Indexed.equiv g) (Nat.zero_le _) (Indexed.equiv g).isLt
    simp only [pdsOk, equiv_ne_zero hg, Bool.or_eq_true, beq_iff_eq, false_or] at hj
    rw [sumTo_eq, ← sum_equiv] at hj
    simp only [← Indexed.equiv_add] at hj
    rw [← Finset.sum_congr rfl fun x _ => by
      rw [← skewInd_eq_ofMasks mem_b, ← skewInd_eq_ofMasks mem_b]] at hj
    have hc : ((((b ×ˢ b).filter fun p => p.1 - p.2 = g).card : ℕ) : ℤ) =
        if g ∈ b then 1 else 2 := by
      rw [← sum_skewInd_mul, hj]
      simp only [mem_b]
    by_cases hgb : g ∈ b
    · simp only [hgb, ↓reduceIte] at hc ⊢; exact_mod_cast hc
    · simp only [hgb, ↓reduceIte] at hc ⊢; exact_mod_cast hc

/-! ### `Q − B` is O64 -/

theorem skewMinus_check : ∀ x : G,
    (if qMask.testBit (Indexed.equiv x) = true ∧ ¬ bMask.testBit (Indexed.equiv x) = true then
      (1 : SignType) else if bMask.testBit (Indexed.equiv x) = true ∧
        ¬ qMask.testBit (Indexed.equiv x) = true then -1 else 0) = Answer.N14597.sds x := by
  decide +kernel

theorem skewMinus_eq : skewMinus q b = Answer.N14597.sds := by
  funext x
  simp only [skewMinus, mem_q, mem_b]
  exact skewMinus_check x

theorem card_q : q.card = 121 := by decide +kernel

theorem card_b : b.card = 22 := by decide +kernel

/-- O64 is an SDS (243, 121, 40), from Remark skewpds alone. -/
theorem isSDS_sds : IsSDS 121 40 Answer.N14597.sds := by
  have h := isSDS_skewMinus isSkewHadamard_q isPDS_b rfl
  rw [card_q, card_b, skewMinus_eq] at h
  norm_num at h
  exact h

/-- The paper's parameters at `r, s = 4, −5`: `k = (v − 1)/2 = 121`, `4 n = v + (r − s)² = 324`. -/
theorem params : 2 * q.card + 1 = Fintype.card G ∧
    4 * ((q.card : ℤ) - ((60 : ℕ) + (2 : ℕ) - b.card)) = Fintype.card G + (4 - (-5)) ^ 2 :=
  skewMinus_params isSkewHadamard_q (by simp) (by norm_num) (by rw [card_b]; norm_num)

end SignedDifferenceSets.Tests.SkewPdsO64
