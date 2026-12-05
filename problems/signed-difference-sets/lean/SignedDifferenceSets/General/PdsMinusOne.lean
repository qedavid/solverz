module

public import SignedDifferenceSets.Rds

/-!
# P2, Result rem:pds: a PDS with λ − μ = −1 gives the SDS `2P − G + [0]`

Hollon, Rangaswamy and Setlur (Thm. 4); He, Chen and Ge (Lemma 3.1). `P` a partial difference
set (`IsPDS`: `−P = P`, `0 ∉ P`) with parameters `(v, k, λ, μ)` and `λ − μ = −1`. Then
`D = 2P − G + [0]` (`twoPMinusG`: `+1` on `P`, `−1` on the other nonzero elements, `0` at `0`) is
an SDS with parameters `(v, v − 1, v − 4k + 4μ − 2)`. In group-ring terms, with
`P² = (k − μ) − P + μ G`:
`D D⁻¹ = 4P² − 4P(G − 1) + (G − 1)² = (4k − 4μ + 1) + (v − 4k + 4μ − 2) G`.
Pointwise, at `g ≠ 0` the signed count is `4 c(g) − 4k + v − 2 + 2·1_P(g) + 2·1_P(−g)`, with
`c(g) = λ` on `P` and `μ` off it.
-/

@[expose] public section

namespace SignedDifferenceSets.General

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `2P − G + [0]`: `+1` on `P`, `0` at `0`, `−1` elsewhere. -/
def twoPMinusG (P : Finset G) (x : G) : SignType :=
  if x ∈ P then 1 else if x = 0 then 0 else -1

omit [Fintype G] in
/-- With `0 ∉ P`, `twoPMinusG P` is the group-ring element `2P − G + [0]`. -/
theorem coe_twoPMinusG {P : Finset G} (h0 : (0 : G) ∉ P) (x : G) :
    (twoPMinusG P x : ℤ) = 2 * setInd P x - 1 + (if x = 0 then 1 else 0) := by
  unfold twoPMinusG setInd
  by_cases hx : x = 0
  · subst hx
    simp [h0]
  · by_cases hxP : x ∈ P <;> simp [hx, hxP]

omit [Fintype G] in
/-- `D(x) D(x + g)` at `g ≠ 0`, with the two correction terms at `x = −g` and `x = 0`. -/
theorem twoPMinusG_mul {P : Finset G} (h0 : (0 : G) ∉ P) {g : G} (hg : g ≠ 0) (x : G) :
    (twoPMinusG P x : ℤ) * twoPMinusG P (x + g) =
      4 * (setInd P x * setInd P (x + g)) - 2 * setInd P x - 2 * setInd P (x + g) + 1 +
        (if x = -g then 2 * setInd P (-g) - 1 else 0) +
          (if x = 0 then 2 * setInd P g - 1 else 0) := by
  have hP0 : setInd P 0 = 0 := by simp [setInd, h0]
  rw [coe_twoPMinusG h0, coe_twoPMinusG h0]
  by_cases hx0 : x = 0
  · subst hx0
    have : (0 : G) ≠ -g := fun h => hg (neg_eq_zero.mp h.symm)
    simp only [zero_add, hP0, hg, this, ite_true, ite_false]
    ring
  by_cases hxg : x = -g
  · subst hxg
    simp only [neg_add_cancel, hP0, hx0, ite_true, ite_false]
    ring
  · have hxg' : x + g ≠ 0 := fun h => hxg (eq_neg_of_add_eq_zero_left h)
    simp only [hx0, hxg, hxg', ite_false]
    ring

/-- **Result rem:pds** (Hollon, Rangaswamy and Setlur, Thm. 4): a partial difference set `P` with
parameters `(v, k, λ, μ)` and `λ − μ = −1` gives the SDS `2P − G + [0]` with parameters
`(v, v − 1, v − 4k + 4μ − 2)`. -/
theorem IsPDS.isSDS_twoPMinusG {P : Finset G} {lam' mu : ℕ} (hP : IsPDS P lam' mu)
    (hdiff : (lam' : ℤ) - mu = -1) :
    IsSDS (Fintype.card G - 1) ((Fintype.card G : ℤ) - 4 * P.card + 4 * mu - 2)
      (twoPMinusG P) := by
  obtain ⟨hneg, h0, hcount⟩ := hP
  refine ⟨?_, fun g hg => ?_⟩
  · have : (Finset.univ.filter fun x => twoPMinusG P x ≠ 0) = Finset.univ.erase 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      unfold twoPMinusG
      by_cases hx : x = 0
      · subst hx
        simp [h0]
      · by_cases hxP : x ∈ P <;> simp [hx, hxP]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  · have hsymm : setInd P (-g) = setInd P g := by
      have : -g ∈ P ↔ g ∈ P := by rw [← Finset.mem_neg', hneg]
      simp only [setInd, this]
    have hc : (setCorr P P g : ℤ) = if g ∈ P then (lam' : ℤ) else mu := by
      have : setCorr P P g = ((P ×ˢ P).filter fun p => p.1 - p.2 = g).card :=
        (card_pairs_sub_eq P g).symm
      rw [this, hcount g hg]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun x _ => twoPMinusG_mul h0 hg x]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_setInd_mul,
      sum_setInd, sum_setInd_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsymm, hc]
    unfold setInd
    split_ifs <;> linarith

/-- Result rem:pds, existence form: such a `P` gives an SDS `(v, v − 1, v − 4k + 4μ − 2)` on `G`. -/
theorem IsPDS.hasSDS_twoPMinusG {P : Finset G} {lam' mu : ℕ} (hP : IsPDS P lam' mu)
    (hdiff : (lam' : ℤ) - mu = -1) :
    HasSDS G (Fintype.card G - 1) ((Fintype.card G : ℤ) - 4 * P.card + 4 * mu - 2) :=
  ⟨twoPMinusG P, IsPDS.isSDS_twoPMinusG hP hdiff⟩

end SignedDifferenceSets.General
