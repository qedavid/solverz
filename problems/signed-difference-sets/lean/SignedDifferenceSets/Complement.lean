module

public import SignedDifferenceSets.Square
public import SignedDifferenceSets.Symmetry
public import SignedDifferenceSets.LinearMaps

/-!
# Complement positivity (T-A7, P1)

For an SDS `D` with sum `σ` the complement `X = 1 − D` is `0` on plus, `1` on zero and `2` on
minus points, and `∑ₓ X x X (x + g) = μ := v − 2σ + λ` for `g ≠ 0`. By the values,
`μ = cZ + 2 cZN + 2 cNZ + 4 cN` (pair counts at difference `g`, all `≥ 0`); at an involution `g`
the minus pairs `{x, x + g}` come in twos, so `cN g` is even.

The rule (`CompRow`): make `σ = s ≥ 0` (C2), so `m = (k − s)/2` points are minus. Let `E` be the
subset sums of a list of involutions (`spanList`), a subgroup with `e` elements. Then
`cN g ≤ ⌊μ/4⌋` off `E`, `cN g ≤ 2 ⌊μ/8⌋` on `E ∖ 0` and `∑_{g ≠ 0} cN g = m (m − 1)`; and
`e ∑_{g ∈ E} cN g = ∑ₜ fₜ²`
with `fₜ` the minus points of `t + E`, which `(f − a)(f − a − 1) ≥ 0` bounds below by
`(2a + 1) e m − v a (a + 1)` for any integer `a`. A row breaking either bound has no SDS.
-/

@[expose] public section

namespace SignedDifferenceSets

open Finset

/-! ### The identity and its count form -/

section Pointwise

variable {G : Type*}

/-- The complement `1 − D`: `0` on plus, `1` on zero, `2` on minus points. -/
def compl (D : G → SignType) (x : G) : ℤ := 1 - (D x : ℤ)

/-- `1` on the zeros of `D`. -/
def zInd (D : G → SignType) (x : G) : ℤ := if D x = 0 then 1 else 0

/-- `1` on the minus points of `D`. -/
def nInd (D : G → SignType) (x : G) : ℤ := if D x = -1 then 1 else 0

theorem compl_eq (D : G → SignType) (x : G) : compl D x = zInd D x + 2 * nInd D x := by
  unfold compl zInd nInd
  cases D x <;> simp

theorem zInd_nonneg (D : G → SignType) (x : G) : 0 ≤ zInd D x := by
  unfold zInd; split_ifs <;> norm_num

theorem nInd_nonneg (D : G → SignType) (x : G) : 0 ≤ nInd D x := by
  unfold nInd; split_ifs <;> norm_num

theorem nInd_mul_self (D : G → SignType) (x : G) : nInd D x * nInd D x = nInd D x := by
  unfold nInd; split_ifs <;> norm_num

end Pointwise

section Sums

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- The pairs `(x, x + g)` weighted by `a x * b (x + g)`. -/
def pairCount (a b : G → ℤ) (g : G) : ℤ := ∑ x, a x * b (x + g)

theorem pairCount_nonneg {a b : G → ℤ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (g : G) :
    0 ≤ pairCount a b g :=
  sum_nonneg fun x _ => mul_nonneg (ha x) (hb _)

theorem sum_add_right (f : G → ℤ) (g : G) : ∑ x, f (x + g) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight g) _ _ fun _ => rfl

/-- T-A7: `∑ₓ (1 − D x)(1 − D (x + g)) = v − 2σ + λ` for `g ≠ 0`. -/
theorem IsSDS.pairCount_compl (hD : IsSDS k lam D) {g : G} (hg : g ≠ 0) :
    pairCount (compl D) (compl D) g = Fintype.card G - 2 * ∑ x, (D x : ℤ) + lam := by
  have e : ∀ x, compl D x * compl D (x + g) = 1 - D x - D (x + g) + D x * D (x + g) :=
    fun x => by unfold compl; ring
  have hs : ∑ x, (D (x + g) : ℤ) = ∑ x, (D x : ℤ) := sum_add_right (fun x => (D x : ℤ)) g
  simp only [pairCount, e, sum_add_distrib, sum_sub_distrib, hs, hD.2 g hg, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  ring

/-- The count form: `X X' = cZ + 2 cZN + 2 cNZ + 4 cN` at every `g`. -/
theorem pairCount_compl_eq (D : G → SignType) (g : G) :
    pairCount (compl D) (compl D) g = pairCount (zInd D) (zInd D) g +
      2 * pairCount (zInd D) (nInd D) g + 2 * pairCount (nInd D) (zInd D) g +
      4 * pairCount (nInd D) (nInd D) g := by
  simp only [pairCount, compl_eq, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- `4 cN g ≤ μ` at every `g ≠ 0`. -/
theorem IsSDS.four_pairCount_le (hD : IsSDS k lam D) {g : G} (hg : g ≠ 0) :
    4 * pairCount (nInd D) (nInd D) g ≤ Fintype.card G - 2 * ∑ x, (D x : ℤ) + lam := by
  rw [← hD.pairCount_compl hg, pairCount_compl_eq]
  have := pairCount_nonneg (zInd_nonneg D) (zInd_nonneg D) g
  have := pairCount_nonneg (zInd_nonneg D) (nInd_nonneg D) g
  have := pairCount_nonneg (nInd_nonneg D) (zInd_nonneg D) g
  linarith

/-- At an involution `g` the pairs `(x, x + g)` and `(x + g, x)` of `a`'s autocorrelation pair
up, so the count is even. -/
theorem even_pairCount (a : G → ℤ) {g : G} (hg : g ≠ 0) (h2 : g + g = 0) :
    Even (pairCount a a g) := by
  rw [← ZMod.intCast_eq_zero_iff_even, pairCount]
  push_cast
  refine sum_involution (fun x _ => x + g) (fun x _ => ?_) (fun x _ _ hx => hg ?_)
    (fun x _ => mem_univ _) (fun x _ => ?_)
  · rw [add_assoc, h2, add_zero, mul_comm (a (x + g) : ZMod 2), ← two_mul]
    exact mul_eq_zero_of_left (by decide) _
  · simpa using hx
  · rw [add_assoc, h2, add_zero]

/-- The minus points number `(k − σ)/2`. -/
theorem IsSDS.two_sum_nInd (hD : IsSDS k lam D) :
    2 * ∑ x, nInd D x = k - ∑ x, (D x : ℤ) := by
  rw [← hD.sum_abs, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by unfold nInd; cases D x <;> simp

/-- `∑_g cN g = m²`. -/
theorem sum_pairCount (a : G → ℤ) : ∑ g, pairCount a a g = (∑ x, a x) * ∑ x, a x := by
  simp only [pairCount]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  exact congrArg _ (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl)

theorem pairCount_nInd_zero (D : G → SignType) :
    pairCount (nInd D) (nInd D) 0 = ∑ x, nInd D x := by
  simp only [pairCount, add_zero, nInd_mul_self]

end Sums

/-! ### Subgroups of involutions -/

section Span

variable {G : Type*} [AddCommGroup G]

/-- The subset sums of `bs`. -/
def spanList : List G → List G
  | [] => [0]
  | b :: bs => spanList bs ++ (spanList bs).map (· + b)

theorem zero_mem_spanList : (bs : List G) → (0 : G) ∈ spanList bs
  | [] => List.mem_singleton_self _
  | _ :: bs => List.mem_append_left _ (zero_mem_spanList bs)

theorem length_spanList : (bs : List G) → (spanList bs).length = 2 ^ bs.length
  | [] => rfl
  | b :: bs => by
    simp only [spanList, List.length_append, List.length_map, length_spanList bs,
      List.length_cons, pow_succ]
    ring

/-- Subset sums of involutions are involutions. -/
theorem two_of_mem_spanList : (bs : List G) → (∀ b ∈ bs, b + b = 0) →
    ∀ x ∈ spanList bs, x + x = 0
  | [], _, x, hx => by rw [List.mem_singleton.1 hx, add_zero]
  | b :: bs, h, x, hx => by
    have ih := two_of_mem_spanList bs fun c hc => h c (List.mem_cons_of_mem _ hc)
    rcases List.mem_append.1 hx with hx | hx
    · exact ih x hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hb := h b List.mem_cons_self
      calc y + b + (y + b) = (y + y) + (b + b) := by abel
        _ = 0 := by rw [ih y hy, hb, add_zero]

/-- Subset sums of involutions are closed under addition. -/
theorem add_mem_spanList : (bs : List G) → (∀ b ∈ bs, b + b = 0) →
    ∀ x ∈ spanList bs, ∀ y ∈ spanList bs, x + y ∈ spanList bs
  | [], _, x, hx, y, hy => by
    rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy, add_zero]; exact List.mem_singleton_self _
  | b :: bs, h, x, hx, y, hy => by
    have ih := add_mem_spanList bs fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hb := h b List.mem_cons_self
    simp only [spanList, List.mem_append, List.mem_map] at hx hy ⊢
    rcases hx with hx | ⟨x', hx', rfl⟩ <;> rcases hy with hy | ⟨y', hy', rfl⟩
    · exact Or.inl (ih x hx y hy)
    · exact Or.inr ⟨x + y', ih x hx y' hy', by abel⟩
    · exact Or.inr ⟨x' + y, ih x' hx' y hy, by abel⟩
    · refine Or.inl ?_
      have : x' + b + (y' + b) = x' + y' + (b + b) := by abel
      rw [this, hb, add_zero]
      exact ih x' hx' y' hy'

end Span

section Rule

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- `t ↦ ∑_{h ∈ E} a (t + h)`, the weight of `a` on the coset `t + E`. -/
def cosetSum (E : Finset G) (a : G → ℤ) (t : G) : ℤ := ∑ h ∈ E, a (t + h)

/-- On a subgroup `E` of involutions, `∑ₜ fₜ² = |E| ∑_{h ∈ E} c h`. -/
theorem sum_cosetSum_sq {E : Finset G} (hadd : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E)
    (h2 : ∀ x ∈ E, x + x = 0) (a : G → ℤ) :
    ∑ t, cosetSum E a t * cosetSum E a t = E.card * ∑ h ∈ E, pairCount a a h := by
  simp only [cosetSum, sum_mul_sum]
  rw [sum_comm]
  have inner : ∀ g ∈ E, ∑ t, ∑ h ∈ E, a (t + g) * a (t + h) = ∑ h ∈ E, pairCount a a h := by
    intro g hg
    rw [sum_comm]
    have shift : ∀ h ∈ E, ∑ t, a (t + g) * a (t + h) = pairCount a a (h + g) := by
      intro h _
      refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun t => ?_
      simp only [Equiv.coe_addRight]
      congr 2
      calc t + h = t + g + (h + g) - (g + g) := by abel
        _ = t + g + (h + g) := by rw [h2 g hg, sub_zero]
    rw [sum_congr rfl shift]
    refine sum_nbij' (· + g) (· + g) (fun h hh => hadd h hh g hg) (fun h hh => hadd h hh g hg)
      (fun h _ => by rw [add_assoc, h2 g hg, add_zero]) (fun h _ => by
        rw [add_assoc, h2 g hg, add_zero]) fun h _ => rfl
  rw [sum_congr rfl inner, sum_const, nsmul_eq_mul]

/-- `∑ₜ fₜ = |E| ∑ a`. -/
theorem sum_cosetSum (E : Finset G) (a : G → ℤ) : ∑ t, cosetSum E a t = E.card * ∑ x, a x := by
  simp only [cosetSum]
  rw [sum_comm, sum_congr rfl fun h _ => sum_add_right a h, sum_const, nsmul_eq_mul]

/-- `f² ≥ (2a + 1) f − a (a + 1)` on the integers. -/
theorem sq_ge_lin (f a : ℤ) : (2 * a + 1) * f - a * (a + 1) ≤ f * f := by
  rcases le_or_gt f a with h | h
  · nlinarith
  · nlinarith

/-! ### The rule -/

/-- The bounds on `m (m − 1)`, given `m` minus points, `μ`, `v` and the subgroup size `e`:
the pair bound and the coset bound with parameter `a`. -/
def CompBounds (v e : ℤ) (m μ a : ℤ) : Prop :=
  m * (m - 1) ≤ (v - e) * (μ / 4) + (e - 1) * (2 * (μ / 8)) ∧
    2 * a * e * m - v * a * (a + 1) ≤ e * (e - 1) * (2 * (μ / 8))

/-- An SDS with sum `σ` meets both bounds for `m = (k − σ)/2`, `μ = v − 2σ + λ` and any subgroup
`E` of involutions. -/
theorem IsSDS.compBounds (hD : IsSDS k lam D) {E : Finset G} (h0 : (0 : G) ∈ E)
    (hadd : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E) (h2 : ∀ x ∈ E, x + x = 0) (a : ℤ) :
    CompBounds (Fintype.card G) E.card ((k - ∑ x, (D x : ℤ)) / 2)
      (Fintype.card G - 2 * ∑ x, (D x : ℤ) + lam) a := by
  classical
  have hm2 : (k - ∑ x, (D x : ℤ)) / 2 = ∑ x, nInd D x := by rw [← hD.two_sum_nInd]; omega
  rw [hm2]
  have h4 : ∀ g, g ≠ 0 → 4 * pairCount (nInd D) (nInd D) g ≤
      (Fintype.card G : ℤ) - 2 * ∑ x, (D x : ℤ) + lam := fun g hg => hD.four_pairCount_le hg
  generalize (Fintype.card G : ℤ) - 2 * ∑ x, (D x : ℤ) + lam = μ at h4 ⊢
  have hq : ∀ g, g ≠ 0 → pairCount (nInd D) (nInd D) g ≤ μ / 4 := fun g hg => by
    have := h4 g hg; omega
  have hq' : ∀ g ∈ E.erase 0, pairCount (nInd D) (nInd D) g ≤ 2 * (μ / 8) := fun g hg => by
    have hg0 := ne_of_mem_erase hg
    have := h4 g hg0
    obtain ⟨r, hr⟩ := even_pairCount (nInd D) hg0 (h2 g (mem_of_mem_erase hg))
    omega
  have hE1 : ∑ g ∈ E.erase 0, pairCount (nInd D) (nInd D) g ≤ (E.card - 1) * (2 * (μ / 8)) := by
    have := sum_le_sum hq'
    rwa [sum_const, card_erase_of_mem h0, nsmul_eq_mul, Nat.cast_sub (card_pos.2 ⟨0, h0⟩),
      Nat.cast_one] at this
  have hE : ∑ g ∈ E, pairCount (nInd D) (nInd D) g =
      ∑ x, nInd D x + ∑ g ∈ E.erase 0, pairCount (nInd D) (nInd D) g := by
    rw [← add_sum_erase _ _ h0, pairCount_nInd_zero]
  have hEc : (0 : ℤ) ≤ E.card := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · -- the pair bound
    have hall := sum_pairCount (nInd D)
    rw [← sum_sdiff (subset_univ E), hE] at hall
    have hout : ∑ g ∈ univ \ E, pairCount (nInd D) (nInd D) g ≤
        (Fintype.card G - E.card) * (μ / 4) := by
      have := sum_le_sum fun g (hg : g ∈ univ \ E) =>
        hq g fun h => (mem_sdiff.1 hg).2 (h ▸ h0)
      rwa [sum_const, card_sdiff_of_subset (subset_univ E), card_univ, nsmul_eq_mul,
        Nat.cast_sub (card_le_univ E)] at this
    nlinarith
  · -- the coset bound
    have h1 := sum_cosetSum_sq hadd h2 (nInd D)
    have h3 := sum_cosetSum E (nInd D)
    have h5 : ∑ t, ((2 * a + 1) * cosetSum E (nInd D) t - a * (a + 1)) ≤
        ∑ t, cosetSum E (nInd D) t * cosetSum E (nInd D) t :=
      sum_le_sum fun t _ => sq_ge_lin _ a
    rw [sum_sub_distrib, ← mul_sum, h3, sum_const, card_univ, nsmul_eq_mul, h1, hE] at h5
    have h6 := mul_le_mul_of_nonneg_left hE1 hEc
    nlinarith

end Rule

/-- A row for the rule: the group `Grp ms`, `(k, λ)`, the sum `s ≥ 0`, the coset parameter `a`
and the coordinates of the involutions spanning `E`. -/
structure CompRow where
  ms : List ℕ
  k : ℕ
  lam : ℤ
  s : ℕ
  a : ℤ
  bs : List (List ℕ)

/-- The involutions of a row as elements of its group. -/
def CompRow.gens (r : CompRow) : List (Grp r.ms) := r.bs.map (Grp.ofList r.ms)

/-- The row's checks: positive factors, `s² = k + λ (v − 1)`, the generators are involutions with
distinct subset sums, and one of the two bounds fails for `σ = s`. -/
def CompRow.Kills (r : CompRow) : Prop :=
  (∀ m ∈ r.ms, 0 < m) ∧ ((r.s : ℤ) ^ 2 = r.k + r.lam * ((r.ms.prod : ℤ) - 1)) ∧
    (∀ b ∈ r.gens, b + b = 0) ∧ (spanList r.gens).Nodup ∧
    ¬ CompBounds r.ms.prod (2 ^ r.bs.length) ((r.k - r.s) / 2) (r.ms.prod - 2 * r.s + r.lam) r.a

instance CompRow.instDecidableKills (r : CompRow) : Decidable r.Kills := by
  unfold CompRow.Kills CompBounds; infer_instance

/-- A row the rule kills has no SDS, whatever `Fintype` instance its group carries. -/
theorem CompRow.not_hasSDS {r : CompRow} (h : r.Kills) (inst : Fintype (Grp r.ms)) :
    ¬ @HasSDS (Grp r.ms) _ inst r.k r.lam := by
  obtain ⟨-, hs, h2, hnd, hb⟩ := h
  rintro ⟨D, hD⟩
  have hv : (Fintype.card (Grp r.ms) : ℤ) = r.ms.prod := by rw [Grp.card_eq]
  set E := (spanList r.gens).toFinset
  have hcard : (E.card : ℤ) = 2 ^ r.bs.length := by
    rw [List.toFinset_card_of_nodup hnd, length_spanList, CompRow.gens, List.length_map]
    push_cast; rfl
  have hE0 : (0 : Grp r.ms) ∈ E := List.mem_toFinset.2 (zero_mem_spanList _)
  have hEadd : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E := fun x hx y hy => List.mem_toFinset.2
    (add_mem_spanList _ h2 x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy))
  have hE2 : ∀ x ∈ E, x + x = 0 := fun x hx => two_of_mem_spanList _ h2 x (List.mem_toFinset.1 hx)
  have hsq := hD.sum_sq
  rw [hv] at hsq
  -- `σ = ± s`; negate `D` if needed
  have key : ∀ D' : Grp r.ms → SignType, IsSDS r.k r.lam D' → ∑ x, (D' x : ℤ) = r.s → False := by
    intro D' hD' hσ
    have := hD'.compBounds hE0 hEadd hE2 r.a
    rw [hσ, hv, hcard] at this
    exact hb this
  have hσ : (∑ x, (D x : ℤ)) = r.s ∨ (∑ x, (D x : ℤ)) = -r.s := by
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [hsq, hs]
  rcases hσ with hσ | hσ
  · exact key D hD hσ
  · refine key _ hD.neg ?_
    simp only [SignType.coe_neg, sum_neg_distrib, hσ, neg_neg]

end SignedDifferenceSets
