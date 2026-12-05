module

public import SignedDifferenceSets.Pds

/-!
# A skew Hadamard difference set minus a PDS with λ − μ = −1 (Remark skewpds)

`Q` a skew Hadamard difference set (`IsSkewHadamard`: `Q ∩ −Q = ∅`, `Q ∪ −Q = G ∖ {0}`, every
`g ≠ 0` a difference of two elements of `Q` in `λ_Q` ways) and `B` a PDS (`IsPDS`: `−B = B`,
`0 ∉ B`) with `λ_B − μ_B = −1`. Then `Q − B` (`skewMinus`) is an SDS with `k = |Q|` and
`λ = λ_Q + μ_B − |B|` (`isSDS_skewMinus`). In group-ring terms, with `Q + Q⁻¹ = G − 1` and
`B² = (|B| − μ_B) − B + μ_B G`:
`(Q − B)(Q − B)⁻¹ = QQ⁻¹ − B(Q + Q⁻¹) + B² = (|Q| − λ_Q + |B| − μ_B) + (λ_Q − |B| + μ_B) G`.
With `|Q| = (v − 1)/2`, `λ_Q = (v − 3)/4` and the PDS's nontrivial eigenvalues `r, s`
(`r + s = λ_B − μ_B`, `r s = μ_B − |B|`) this is `k = (v − 1)/2`, `n = (v + (r − s)²)/4`
(`skewMinus_params`).
-/

@[expose] public section

open scoped Pointwise

namespace SignedDifferenceSets

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A skew Hadamard difference set: `Q ∩ −Q = ∅`, `Q ∪ −Q = G ∖ {0}`, and every `g ≠ 0` is
`x − y` for exactly `lam` pairs `(x, y) ∈ Q × Q`. -/
def IsSkewHadamard (Q : Finset G) (lam : ℕ) : Prop :=
  Disjoint Q (-Q) ∧ Q ∪ -Q = Finset.univ.erase 0 ∧
    ∀ g : G, g ≠ 0 → ((Q ×ˢ Q).filter fun p => p.1 - p.2 = g).card = lam

/-- `Q − B`: `+1` on `Q ∖ B`, `−1` on `B ∖ Q`, `0` elsewhere. -/
def skewMinus (Q B : Finset G) (x : G) : SignType :=
  if x ∈ Q ∧ x ∉ B then 1 else if x ∈ B ∧ x ∉ Q then -1 else 0

/-- The indicator of `S` in `ℤ`. -/
def skewInd (S : Finset G) (x : G) : ℤ := if x ∈ S then 1 else 0

omit [AddCommGroup G] [Fintype G] in
theorem skewMinus_coe (Q B : Finset G) (x : G) :
    (skewMinus Q B x : ℤ) = skewInd Q x - skewInd B x := by
  unfold skewMinus skewInd
  by_cases hQ : x ∈ Q <;> by_cases hB : x ∈ B <;> simp [hQ, hB]

omit [AddCommGroup G] [Fintype G] in
theorem skewInd_mul_self (S : Finset G) (x : G) : skewInd S x * skewInd S x = skewInd S x := by
  unfold skewInd; split_ifs <;> simp

omit [AddCommGroup G] in
theorem sum_skewInd (S : Finset G) : ∑ x, skewInd S x = S.card := by
  simp only [skewInd, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

omit [Fintype G] in
theorem skewInd_neg {B : Finset G} (hB : -B = B) (x : G) : skewInd B (-x) = skewInd B x := by
  have h : -x ∈ B ↔ x ∈ B := by rw [← Finset.mem_neg', hB]
  simp only [skewInd, h]

/-- `Q` and `−Q` partition the nonzero elements. -/
theorem IsSkewHadamard.skewInd_add_neg {Q : Finset G} {lam : ℕ} (hQ : IsSkewHadamard Q lam)
    (x : G) : skewInd Q x + skewInd Q (-x) = if x = 0 then 0 else 1 := by
  obtain ⟨hdis, hunion, -⟩ := hQ
  have hmem : x ∈ Q ∨ -x ∈ Q ↔ x ≠ 0 := by
    have := congrArg (x ∈ ·) hunion
    simpa [Finset.mem_union, Finset.mem_neg'] using this
  have hnot : ¬ (x ∈ Q ∧ -x ∈ Q) := fun ⟨h1, h2⟩ =>
    Finset.disjoint_left.1 hdis h1 (Finset.mem_neg'.2 h2)
  unfold skewInd
  by_cases h1 : x ∈ Q <;> by_cases h2 : -x ∈ Q <;> by_cases hx : x = 0 <;>
    simp_all

/-- Pair counts as sums: `#{(x, y) ∈ S × S : x − y = g} = ∑ₓ 1_S(x) 1_S(x + g)`. -/
theorem sum_skewInd_mul (S : Finset G) (g : G) :
    ∑ x, skewInd S x * skewInd S (x + g) = ((S ×ˢ S).filter fun p => p.1 - p.2 = g).card := by
  rw [card_pairs_sub_eq, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold skewInd
  by_cases h1 : x ∈ S <;> by_cases h2 : x + g ∈ S <;> simp [h1, h2]

/-- The cross terms: `∑ₓ 1_Q(x) 1_B(x + g) + ∑ₓ 1_B(x) 1_Q(x + g) = |B| − 1_B(−g)`. -/
theorem IsSkewHadamard.sum_cross {Q B : Finset G} {lam : ℕ} (hQ : IsSkewHadamard Q lam)
    (hB : -B = B) (g : G) :
    ∑ x, skewInd Q x * skewInd B (x + g) + ∑ x, skewInd B x * skewInd Q (x + g) =
      B.card - skewInd B (-g) := by
  have e1 : ∑ x, skewInd Q x * skewInd B (x + g) =
      ∑ y, skewInd B y * skewInd Q (-(y + g)) := by
    refine Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.subRight g)) _ _ fun x => ?_
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply, sub_add_cancel, neg_neg]
    rw [show -x - g = -(x + g) by abel, skewInd_neg hB, mul_comm]
  rw [e1, ← Finset.sum_add_distrib]
  have e2 : ∀ y, skewInd B y * skewInd Q (-(y + g)) + skewInd B y * skewInd Q (y + g) =
      skewInd B y - (if y = -g then skewInd B (-g) else 0) := by
    intro y
    have h := hQ.skewInd_add_neg (y + g)
    by_cases hy : y = -g
    · subst hy
      simp only [neg_add_cancel, ↓reduceIte] at h ⊢
      rw [← mul_add, add_comm, h]; ring
    · have hy' : y + g ≠ 0 := fun h0 => hy (eq_neg_of_add_eq_zero_left h0)
      simp only [hy', ↓reduceIte, hy] at h ⊢
      rw [← mul_add, add_comm, h]; ring
  rw [Finset.sum_congr rfl fun y _ => e2 y, Finset.sum_sub_distrib, sum_skewInd,
    Finset.sum_ite_eq' Finset.univ (-g)]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- **Remark skewpds.** A skew Hadamard difference set `Q` (`λ_Q`) minus a PDS `B` with
`λ_B + 1 = μ_B` is an SDS with parameters (|G|, |Q|, λ_Q + μ_B − |B|). -/
theorem isSDS_skewMinus {Q B : Finset G} {lamQ lamB muB : ℕ} (hQ : IsSkewHadamard Q lamQ)
    (hB : IsPDS B lamB muB) (hdiff : lamB + 1 = muB) :
    IsSDS Q.card ((lamQ : ℤ) + muB - B.card) (skewMinus Q B) := by
  obtain ⟨hneg, h0, hcount⟩ := hB
  have hexp : ∀ g, ∑ x, (skewMinus Q B x : ℤ) * skewMinus Q B (x + g) =
      ∑ x, skewInd Q x * skewInd Q (x + g) -
        (∑ x, skewInd Q x * skewInd B (x + g) + ∑ x, skewInd B x * skewInd Q (x + g)) +
        ∑ x, skewInd B x * skewInd B (x + g) := by
    intro g
    simp only [skewMinus_coe, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨?_, fun g hg => ?_⟩
  · have hcard : (((Finset.univ.filter fun x => skewMinus Q B x ≠ 0).card : ℕ) : ℤ) =
        ∑ x, (skewMinus Q B x : ℤ) * skewMinus Q B (x + 0) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by
        rw [add_zero]; cases skewMinus Q B x <;> simp
    have h := hexp 0
    simp only [add_zero, skewInd_mul_self, sum_skewInd] at h
    have hc := hQ.sum_cross hneg 0
    simp only [add_zero, neg_zero] at hc
    have hB0 : skewInd B 0 = 0 := by simp [skewInd, h0]
    rw [hc, hB0] at h
    have : (((Finset.univ.filter fun x => skewMinus Q B x ≠ 0).card : ℕ) : ℤ) = Q.card := by
      rw [hcard]; simp only [add_zero]; rw [h]; ring
    exact_mod_cast this
  · rw [hexp g, hQ.sum_cross hneg g, sum_skewInd_mul, sum_skewInd_mul, hQ.2.2 g hg, hcount g hg,
      skewInd_neg hneg]
    unfold skewInd
    by_cases hgB : g ∈ B
    · simp only [hgB, ↓reduceIte]; push_cast [← hdiff]; ring
    · simp only [hgB, ↓reduceIte]; ring

/-- `|G| = 2 |Q| + 1`. -/
theorem IsSkewHadamard.two_mul_card_add_one {Q : Finset G} {lam : ℕ}
    (hQ : IsSkewHadamard Q lam) : 2 * Q.card + 1 = Fintype.card G := by
  obtain ⟨hdis, hunion, -⟩ := hQ
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdis, Finset.card_neg,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h
  have := Fintype.card_pos (α := G)
  omega

/-- `|G| = 4 λ_Q + 3` (for `G ≠ 0`): `|Q|² = |Q| + (|G| − 1) λ_Q`. -/
theorem IsSkewHadamard.four_mul_add_three {Q : Finset G} {lam : ℕ}
    (hQ : IsSkewHadamard Q lam) (hG : 1 < Fintype.card G) : 4 * lam + 3 = Fintype.card G := by
  have h2 := hQ.two_mul_card_add_one
  have hsum : ∑ g, ∑ x, skewInd Q x * skewInd Q (x + g) = (Q.card : ℤ) * Q.card := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have : ∀ x : G, ∑ g, skewInd Q (x + g) = Q.card := fun x => by
      rw [← sum_skewInd Q]
      exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
    simp only [this, ← Finset.sum_mul, sum_skewInd]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : G))] at hsum
  have hrest : ∑ g ∈ Finset.univ.erase (0 : G), ∑ x, skewInd Q x * skewInd Q (x + g) =
      ((Fintype.card G : ℤ) - 1) * lam := by
    rw [Finset.sum_congr rfl fun g hg => by
      rw [sum_skewInd_mul, hQ.2.2 g (Finset.ne_of_mem_erase hg)]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
    simp
  simp only [add_zero, skewInd_mul_self, sum_skewInd] at hsum
  rw [hrest] at hsum
  have hQ1 : (1 : ℤ) ≤ Q.card := by
    have : 1 ≤ Q.card := by omega
    exact_mod_cast this
  have h2' : (Fintype.card G : ℤ) = 2 * Q.card + 1 := by exact_mod_cast h2.symm
  rw [h2'] at hsum
  have hc : (Q.card : ℤ) = 1 + 2 * lam := by
    have : (Q.card : ℤ) * (Q.card - 1 - 2 * lam) = 0 := by linear_combination -hsum
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have : (Fintype.card G : ℤ) = 4 * lam + 3 := by rw [h2', hc]; ring
  exact_mod_cast this.symm

/-- The paper's parameters: `k = (v − 1)/2` and `n = (v + (r − s)²)/4`, where `r, s` are the
PDS's nontrivial eigenvalues, given by `r + s = λ_B − μ_B = −1` and `r s = μ_B − |B|`. -/
theorem skewMinus_params {Q B : Finset G} {lamQ muB : ℕ} (hQ : IsSkewHadamard Q lamQ)
    (hG : 1 < Fintype.card G) {r s : ℤ} (hrs : r + s = -1) (hrs' : r * s = muB - B.card) :
    2 * Q.card + 1 = Fintype.card G ∧
      4 * ((Q.card : ℤ) - ((lamQ : ℤ) + muB - B.card)) = Fintype.card G + (r - s) ^ 2 := by
  have h2 := hQ.two_mul_card_add_one
  have h4 := hQ.four_mul_add_three hG
  refine ⟨h2, ?_⟩
  have h2' : (Fintype.card G : ℤ) = 2 * Q.card + 1 := by exact_mod_cast h2.symm
  have h4' : (Fintype.card G : ℤ) = 4 * lamQ + 3 := by exact_mod_cast h4.symm
  have : (r - s) ^ 2 = (r + s) ^ 2 - 4 * (r * s) := by ring
  rw [this, hrs, hrs']
  linear_combination -2 * h2' + h4'

/-- Remark skewpds, existence form: `G` has an SDS (|G|, |Q|, λ_Q + μ_B − |B|). -/
theorem hasSDS_skewMinus {Q B : Finset G} {lamQ lamB muB : ℕ} (hQ : IsSkewHadamard Q lamQ)
    (hB : IsPDS B lamB muB) (hdiff : lamB + 1 = muB) :
    HasSDS G Q.card ((lamQ : ℤ) + muB - B.card) :=
  ⟨skewMinus Q B, isSDS_skewMinus hQ hB hdiff⟩

end SignedDifferenceSets
