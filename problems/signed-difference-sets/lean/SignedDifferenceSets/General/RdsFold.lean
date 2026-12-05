module

public import SignedDifferenceSets.Rds

/-!
# P2, Section 10.6: the fold of a relative difference set

`χ : G →+ ZMod 2` gives the sign `sgn χ x = (−1)^χ(x)`. If `χ` is nontrivial on the subgroup
`N` (some `u ∈ N` has `χ u ≠ 0`), an RDS `R` relative to `N` with parameter `λ` has
`χ(R)² = |R|` (`IsRDS.sum_sgn_sq`): `χ(R)² = Σ_g χ(g) c(g)` with `c(0) = |R|`, `c = 0` on
`N ∖ {0}` and `c = λ` off `N`, and `χ` sums to `0` over `G` and over `N`.
In `ZMod (m n)` with `m` odd and `n` even, the character of order `2` is nontrivial on the
subgroup `N` of order `n`: else `N ≤ ker χ` and Lagrange gives `n ∣ mn/2`. So `|R|` is a square
(`IsRDS.isSquare_card_of_cyclic`), and there is no RDS `(469, n, 208, 92/n)` for
`n = 2, 4, 46, 92` (`not_isRDS_469`).
-/

@[expose] public section

namespace SignedDifferenceSets.General

section Sign

variable {G : Type*} [AddCommGroup G]

/-- The sign `(−1)^χ(x)` of `χ : G →+ ZMod 2`. -/
def sgn (χ : G →+ ZMod 2) (x : G) : ℤ := if χ x = 0 then 1 else -1

theorem sgn_zero (χ : G →+ ZMod 2) : sgn χ 0 = 1 := by simp [sgn]

theorem sgn_add (χ : G →+ ZMod 2) (x y : G) : sgn χ (x + y) = sgn χ x * sgn χ y := by
  unfold sgn
  rw [map_add]
  generalize χ x = a
  generalize χ y = b
  revert a b
  decide

theorem sgn_sub (χ : G →+ ZMod 2) (x y : G) : sgn χ (x - y) = sgn χ x * sgn χ y := by
  unfold sgn
  rw [map_sub]
  generalize χ x = a
  generalize χ y = b
  revert a b
  decide

/-- `sgn χ` sums to `0` over a set closed under `± u`, if `χ u ≠ 0`. -/
theorem sum_sgn_eq_zero {χ : G →+ ZMod 2} {A : Finset G} {u : G} (hu : χ u ≠ 0)
    (hA : ∀ x ∈ A, x + u ∈ A) (hA' : ∀ x ∈ A, x - u ∈ A) : ∑ x ∈ A, sgn χ x = 0 := by
  have hsu : sgn χ u = -1 := by simp [sgn, hu]
  have h : ∑ x ∈ A, sgn χ x = ∑ x ∈ A, sgn χ (x + u) :=
    Finset.sum_nbij' (fun x => x - u) (fun x => x + u) hA' hA (fun x _ => sub_add_cancel x u)
      (fun x _ => add_sub_cancel_right x u) (fun x _ => by simp only [sub_add_cancel])
  simp only [sgn_add, hsu, mul_neg, mul_one, Finset.sum_neg_distrib] at h
  linarith

end Sign

section Rds

variable {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]

/-- **The fold of an RDS** (P2, Section 10.6): if `χ` is nontrivial on `N`, an RDS `R` relative
to `N` has `χ(R)² = |R|`. -/
theorem IsRDS.sum_sgn_sq {R N : Finset G} {lam : ℕ} (hR : IsRDS R N lam) {χ : G →+ ZMod 2}
    {u : G} (huN : u ∈ N) (hu : χ u ≠ 0) : (∑ x ∈ R, sgn χ x) ^ 2 = R.card := by
  cases nonempty_fintype G
  have hN := hR.isSubgroupSet
  have h1 : (∑ x ∈ R, sgn χ x) ^ 2 = ∑ p ∈ R ×ˢ R, sgn χ (p.1 - p.2) := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    simp only [sgn_sub]
  have h2 := Finset.sum_fiberwise' (R ×ˢ R) (fun p : G × G => p.1 - p.2) (sgn χ)
  simp only [Finset.sum_const, nsmul_eq_mul] at h2
  have hc : ∀ g, ((((R ×ˢ R).filter fun p => p.1 - p.2 = g).card : ℕ) : ℤ) =
      (if g = 0 then (R.card : ℤ) else 0) + lam * (1 - if g ∈ N then 1 else 0) := by
    intro g
    by_cases hg : g = 0
    · subst hg
      rw [card_pairs_sub_eq]
      simp [hN.zero_mem]
    · rw [hR.2 g hg]
      by_cases hgN : g ∈ N <;> simp [hg, hgN]
  have e : ∀ g, ((if g = 0 then (R.card : ℤ) else 0) + lam * (1 - if g ∈ N then 1 else 0)) *
      sgn χ g = (if g = 0 then (R.card : ℤ) * sgn χ g else 0) + lam * sgn χ g -
        lam * (if g ∈ N then sgn χ g else 0) := by
    intro g
    split_ifs <;> ring
  have hG : ∑ g, sgn χ g = 0 :=
    sum_sgn_eq_zero hu (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
  have hNs : ∑ g ∈ N, sgn χ g = 0 :=
    sum_sgn_eq_zero hu (fun _ hx => hN.add_mem hx huN) (fun _ hx => hN.sub_mem hx huN)
  rw [h1, ← h2]
  simp only [hc, e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq',
    ← Finset.mul_sum, Fintype.sum_ite_mem, hG, hNs, sgn_zero]
  ring

end Rds

/-- **The fold of an RDS in a cyclic group** (P2, Section 10.6): an RDS in `ZMod (m n)` relative
to the subgroup `N` of order `n`, with `m` odd and `n` even, has `|R|` a square. -/
theorem IsRDS.isSquare_card_of_cyclic {m n : ℕ} (hm : Odd m) (hn : Even n)
    {R N : Finset (ZMod (m * n))} {lam : ℕ} (hR : IsRDS R N lam) (hNc : N.card = n) :
    IsSquare R.card := by
  have hN := hR.isSubgroupSet
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h0 := hN.zero_mem
    rw [Finset.card_eq_zero.1 hNc] at h0
    simp at h0
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero hm.pos.ne' hn0⟩
  have h2 : 2 ∣ m * n := Dvd.dvd.mul_left (even_iff_two_dvd.1 hn) m
  obtain ⟨χ, hχ⟩ : ∃ χ : ZMod (m * n) →+ ZMod 2, Function.Surjective χ :=
    ⟨(ZMod.castHom h2 (ZMod 2)).toAddMonoidHom, ZMod.castHom_surjective h2⟩
  -- `χ` is nontrivial on `N`: else `N ≤ ker χ`, and `n ∣ |ker χ| = mn/2` makes `m` even.
  obtain ⟨u, huN, hu⟩ : ∃ u ∈ N, χ u ≠ 0 := by
    by_contra! hall
    let H : AddSubgroup (ZMod (m * n)) :=
      { carrier := ↑N
        add_mem' := fun ha hb => hN.add_mem ha hb
        zero_mem' := hN.zero_mem
        neg_mem' := fun ha => hN.neg_mem ha }
    have hle : H ≤ χ.ker := fun x hx => AddMonoidHom.mem_ker.2 (hall x hx)
    have hH : Nat.card H = n := (Nat.card_eq_finsetCard N).trans hNc
    have hK : m * n = 2 * Nat.card χ.ker := by
      have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup χ.ker
      rwa [Nat.card_zmod, Nat.card_congr
        (QuotientAddGroup.quotientKerEquivOfSurjective χ hχ).toEquiv, Nat.card_zmod] at this
    have hdvd := AddSubgroup.card_dvd_of_le hle
    rw [hH] at hdvd
    obtain ⟨t, ht⟩ := hdvd
    rw [ht] at hK
    have hmt : m = 2 * t := by
      have : n * m = n * (2 * t) := by rw [mul_comm n m, hK]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn0) this
    exact (Nat.not_even_iff_odd.2 hm) ⟨t, by omega⟩
  have hsq := IsRDS.sum_sgn_sq hR huN hu
  refine ⟨(∑ x ∈ R, sgn χ x).natAbs, ?_⟩
  have h : (((∑ x ∈ R, sgn χ x).natAbs * (∑ x ∈ R, sgn χ x).natAbs : ℕ) : ℤ) = R.card := by
    rw [Int.natAbs_mul_self, ← hsq, sq]
  exact_mod_cast h.symm

/-- P2, Section 10.6: there is no RDS `(469, n, 208, 92/n)` in the cyclic group of order `469 n`
for `n = 2, 4, 46, 92`, since `208` is not a square. -/
theorem not_isRDS_469 {n : ℕ} (hn : n = 2 ∨ n = 4 ∨ n = 46 ∨ n = 92)
    {R N : Finset (ZMod (469 * n))} (hRc : R.card = 208) (hNc : N.card = n) :
    ¬ IsRDS R N (92 / n) := by
  intro hR
  have hev : Even n := by rcases hn with rfl | rfl | rfl | rfl <;> decide
  have h := IsRDS.isSquare_card_of_cyclic (by decide) hev hR hNc
  rw [hRc] at h
  obtain ⟨r, hr⟩ := h
  have : r ≤ 15 := by nlinarith
  interval_cases r <;> omega

end SignedDifferenceSets.General
