module

public import SignedDifferenceSets.Pds

/-!
# Relative difference sets

A relative difference set (RDS) `R` in `G` relative to a subgroup `N`, with parameter `λ`:
every `g ∉ N` is a difference `x − y` of two elements of `R` in exactly `λ` ways, and no
`g ∈ N ∖ {0}` is one. With `|G| = mn`, `|N| = n`, `|R| = k` it is an (m, n, k, λ) RDS; in
group-ring terms `R R⁻¹ = k + λ (G − N)`.

The tools for signed combinations `a G + b R + c N` (`RdsSds.lean`): the correlation
`setCorr A B g = |{x ∈ A : x + g ∈ B}|`, the expansion `sigCorr_eq_of_lin` of a signed set's
autocorrelation through them, and their values for an RDS: `R` meets each coset of `N` at most
once, so `setCorr R N g ∈ {0, 1}`, and exactly once when `|R| |N|` leaves no room
(`IsRDS.setCorr_semiregular`, `IsRDS.setCorr_affine`). Counting the pairs of `R` gives
`k² = k + λ (|G| − n)` (`IsRDS.card_sq`), so an affine RDS has `q = nλ + 1`.
-/

@[expose] public section

namespace SignedDifferenceSets

variable {G : Type*} [AddCommGroup G]

/-- `N` (a `Finset`) is a subgroup of `G`: it holds `0` and is closed under subtraction. -/
def IsSubgroupSet (N : Finset G) : Prop :=
  (0 : G) ∈ N ∧ ∀ x ∈ N, ∀ y ∈ N, x - y ∈ N

namespace IsSubgroupSet

variable {N : Finset G}

theorem zero_mem (hN : IsSubgroupSet N) : (0 : G) ∈ N := hN.1

theorem neg_mem (hN : IsSubgroupSet N) {x : G} (hx : x ∈ N) : -x ∈ N := by
  simpa using hN.2 0 hN.1 x hx

theorem add_mem (hN : IsSubgroupSet N) {x y : G} (hx : x ∈ N) (hy : y ∈ N) : x + y ∈ N := by
  simpa using hN.2 x hx (-y) (hN.neg_mem hy)

theorem sub_mem (hN : IsSubgroupSet N) {x y : G} (hx : x ∈ N) (hy : y ∈ N) : x - y ∈ N :=
  hN.2 x hx y hy

theorem neg_mem_iff (hN : IsSubgroupSet N) {x : G} : -x ∈ N ↔ x ∈ N :=
  ⟨fun h => by simpa using hN.neg_mem h, hN.neg_mem⟩

theorem one_le_card (hN : IsSubgroupSet N) : 1 ≤ N.card :=
  Finset.card_pos.mpr ⟨0, hN.1⟩

end IsSubgroupSet

section Rds

variable [DecidableEq G]

/-- `R` is a relative difference set relative to the subgroup `N` with parameter `λ`: every
`g ≠ 0` is `x − y` for exactly `λ` pairs `(x, y) ∈ R × R` if `g ∉ N`, for none if `g ∈ N`. -/
def IsRDS (R N : Finset G) (lam : ℕ) : Prop :=
  IsSubgroupSet N ∧ ∀ g : G, g ≠ 0 →
    ((R ×ˢ R).filter fun p => p.1 - p.2 = g).card = if g ∈ N then 0 else lam

theorem IsRDS.isSubgroupSet {R N : Finset G} {lam : ℕ} (hR : IsRDS R N lam) :
    IsSubgroupSet N := hR.1

end Rds

section Fintype

variable [Fintype G]

/-- The autocorrelation `∑ₓ D(x) D(x + g)` of a signed set. -/
def sigCorr (D : G → SignType) (g : G) : ℤ := ∑ x, (D x : ℤ) * (D (x + g) : ℤ)

/-- `D` is an SDS with parameters (|G|, k, λ) iff its autocorrelation is `k` at `0` and `λ`
elsewhere. -/
theorem isSDS_iff_sigCorr (D : G → SignType) (k : ℕ) (lam : ℤ) :
    IsSDS k lam D ↔ sigCorr D 0 = k ∧ ∀ g : G, g ≠ 0 → sigCorr D g = lam := by
  have h0 : sigCorr D 0 = ((Finset.univ.filter fun x => D x ≠ 0).card : ℤ) := by
    have hx : ∀ x : G, (D x : ℤ) * (D (x + 0) : ℤ) = if D x ≠ 0 then 1 else 0 := by
      intro x
      rw [add_zero]
      cases D x <;> simp
    simp only [sigCorr, hx, Finset.sum_boole]
  unfold IsSDS
  rw [h0, Nat.cast_inj]
  rfl

end Fintype

variable [Fintype G] [DecidableEq G]

/-- The indicator of `A`, as an integer. -/
def setInd (A : Finset G) (x : G) : ℤ := if x ∈ A then 1 else 0

/-- The number of `x ∈ A` with `x + g ∈ B` (the coefficient of `g` in `A⁻¹ B`). -/
def setCorr (A B : Finset G) (g : G) : ℕ :=
  (Finset.univ.filter fun x => x ∈ A ∧ x + g ∈ B).card

omit [AddCommGroup G] in
theorem sum_setInd (A : Finset G) : ∑ x, setInd A x = A.card := by
  simp [setInd]

theorem sum_setInd_add (B : Finset G) (g : G) : ∑ x, setInd B (x + g) = B.card := by
  rw [← sum_setInd B]
  exact Fintype.sum_equiv (Equiv.addRight g) _ _ fun _ => rfl

theorem sum_setInd_mul (A B : Finset G) (g : G) :
    ∑ x, setInd A x * setInd B (x + g) = setCorr A B g := by
  have h : ∀ x, setInd A x * setInd B (x + g) = if x ∈ A ∧ x + g ∈ B then 1 else 0 := by
    intro x
    unfold setInd
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_boole]
  rfl

/-- The autocorrelation of `a G + b R + c N` (as a function `G → ℤ` whose values are
signs) through the correlations of `R` and `N`. -/
theorem sigCorr_eq_of_lin {D : G → SignType} {R N : Finset G} {a b c : ℤ}
    (hD : ∀ x, (D x : ℤ) = a + b * setInd R x + c * setInd N x) (g : G) :
    sigCorr D g = a * a * Fintype.card G + 2 * a * b * R.card + 2 * a * c * N.card +
      b * b * setCorr R R g + b * c * (setCorr R N g + setCorr N R g) +
      c * c * setCorr N N g := by
  unfold sigCorr
  have hx : ∀ x, (D x : ℤ) * (D (x + g) : ℤ) =
      a * a + a * b * setInd R (x + g) + a * c * setInd N (x + g) + a * b * setInd R x +
        a * c * setInd N x + b * b * (setInd R x * setInd R (x + g)) +
        b * c * (setInd R x * setInd N (x + g)) + b * c * (setInd N x * setInd R (x + g)) +
        c * c * (setInd N x * setInd N (x + g)) := by
    intro x
    rw [hD x, hD (x + g)]
    ring
  simp only [hx, Finset.sum_add_distrib, ← Finset.mul_sum, sum_setInd_mul, sum_setInd_add,
    sum_setInd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem setCorr_zero (A B : Finset G) : setCorr A B 0 = (A ∩ B).card := by
  unfold setCorr
  congr 1
  ext x
  simp

/-- Shifting by `g` matches `{x ∈ A : x + g ∈ B}` with `{y ∈ B : y − g ∈ A}`. -/
theorem setCorr_swap (A B : Finset G) (g : G) : setCorr A B g = setCorr B A (-g) := by
  unfold setCorr
  refine Finset.card_nbij' (fun x => x + g) (fun y => y + -g) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact ⟨hy.2, by simpa using hy.1⟩
  · intro x _
    simp
  · intro y _
    simp

/-- `∑_g |{x ∈ A : x + g ∈ B}| = |A| |B|`. -/
theorem sum_setCorr (A B : Finset G) : ∑ g, (setCorr A B g : ℤ) = A.card * B.card := by
  simp only [← sum_setInd_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have h : ∀ x : G, ∑ g, setInd B (x + g) = B.card := fun x => by
    rw [← sum_setInd B]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  simp only [h, ← Finset.sum_mul, sum_setInd]

/-- If `f ≤ 1` on `s` and `∑_s f = |s|`, then `f = 1` on `s`. -/
theorem eq_one_of_sum_eq_card {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (hle : ∀ i ∈ s, f i ≤ 1) (hsum : ∑ i ∈ s, f i = s.card) : ∀ i ∈ s, f i = 1 := by
  have h : ∑ i ∈ s, (1 - f i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    simp
  intro i hi
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => sub_nonneg.mpr (hle j hj)).mp h i hi
  linarith

namespace IsSubgroupSet

variable {N : Finset G}

/-- `N N⁻¹ = |N| N`: `|{x ∈ N : x + g ∈ N}|` is `|N|` on `N`, `0` off it. -/
theorem setCorr_self (hN : IsSubgroupSet N) (g : G) :
    setCorr N N g = if g ∈ N then N.card else 0 := by
  unfold setCorr
  split_ifs with hg
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact fun hx => hN.add_mem hx hg
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨hx, hxg⟩
    exact hg (by simpa using hN.sub_mem hxg hx)

end IsSubgroupSet

namespace IsRDS

variable {R N : Finset G} {lam : ℕ}

/-- `R R⁻¹ = |R| + λ (G − N)`, at `g ≠ 0`. -/
theorem setCorr_self (hR : IsRDS R N lam) {g : G} (hg : g ≠ 0) :
    setCorr R R g = if g ∈ N then 0 else lam := by
  rw [← hR.2 g hg, card_pairs_sub_eq]
  rfl

/-- `R` meets each coset of `N` at most once. -/
theorem setCorr_le_one (hR : IsRDS R N lam) (g : G) : setCorr R N g ≤ 1 := by
  unfold setCorr
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  by_contra hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hN : x - y ∈ N := by
    have := hR.1.sub_mem hx.2 hy.2
    rwa [add_sub_add_right_eq_sub] at this
  have hc := hR.2 (x - y) hd
  simp only [hN, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
  exact @hc (x, y) (Finset.mem_product.mpr ⟨hx.1, hy.1⟩) rfl

/-- Semiregular case `|R| |N| = |G|`: `R` meets every coset of `N` exactly once (`R N = G`). -/
theorem setCorr_semiregular (hR : IsRDS R N lam)
    (hcard : R.card * N.card = Fintype.card G) (g : G) : setCorr R N g = 1 := by
  have h := eq_one_of_sum_eq_card (s := Finset.univ) (f := fun g => (setCorr R N g : ℤ))
    (fun g _ => by exact_mod_cast hR.setCorr_le_one g)
    (by rw [sum_setCorr, Finset.card_univ]; exact_mod_cast hcard) g (Finset.mem_univ g)
  exact_mod_cast h

/-- Affine case `R ∩ N = ∅`, `|R| |N| = |G| − |N|`: `R` meets every coset of `N` other than `N`
exactly once (`R N = G − N`). -/
theorem setCorr_affine (hR : IsRDS R N lam) (hdisj : Disjoint R N)
    (hcard : R.card * N.card + N.card = Fintype.card G) (g : G) :
    setCorr R N g = if g ∈ N then 0 else 1 := by
  have hzero : ∀ g ∈ N, setCorr R N g = 0 := by
    intro g hg
    unfold setCorr
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨hx, hxg⟩
    have : x ∈ N := by simpa using hR.1.sub_mem hxg hg
    exact Finset.disjoint_left.mp hdisj hx this
  split_ifs with hg
  · exact hzero g hg
  · have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ N)
      (fun g => (setCorr R N g : ℤ))
    have h1 : ∑ g ∈ Finset.univ.filter (· ∈ N), (setCorr R N g : ℤ) = 0 :=
      Finset.sum_eq_zero fun g hg => by
        simp only [Finset.mem_filter] at hg
        simp [hzero g hg.2]
    have hc : ((Finset.univ.filter fun g => g ∉ N).card : ℤ) =
        Fintype.card G - N.card := by
      rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_sdiff_of_subset (Finset.subset_univ N), Finset.card_univ]
      have : N.card ≤ Fintype.card G := Finset.card_le_univ N
      push_cast [this]
      ring
    have h := eq_one_of_sum_eq_card (s := Finset.univ.filter fun g => g ∉ N)
      (f := fun g => (setCorr R N g : ℤ))
      (fun g _ => by exact_mod_cast hR.setCorr_le_one g)
      (by
        rw [hc]
        rw [h1, zero_add, sum_setCorr] at hsplit
        rw [hsplit]
        have : ((R.card * N.card + N.card : ℕ) : ℤ) = Fintype.card G := by exact_mod_cast hcard
        push_cast at this
        linarith)
      g (by simp [hg])
    exact_mod_cast h

/-- Counting the pairs of `R`: `|R|² = |R| + λ (|G| − |N|)`. -/
theorem card_sq (hR : IsRDS R N lam) :
    (R.card : ℤ) ^ 2 = R.card + lam * (Fintype.card G - N.card) := by
  have hpt : ∀ g : G, (setCorr R R g : ℤ) =
      (if g = 0 then (R.card : ℤ) else 0) + (if g ∈ N then 0 else (lam : ℤ)) := by
    intro g
    by_cases hg : g = 0
    · subst hg
      simp [setCorr_zero, hR.1.zero_mem]
    · rw [hR.setCorr_self hg]
      split_ifs <;> simp
  have hs := sum_setCorr R R
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul] at hs
  have hc : ((Finset.univ.filter fun g => g ∉ N).card : ℤ) =
      Fintype.card G - N.card := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ N), Finset.card_univ]
    have : N.card ≤ Fintype.card G := Finset.card_le_univ N
    push_cast [this]
    ring
  rw [hc] at hs
  linarith

/-- An affine (q + 1, n, q, λ) RDS (`|G| = n (q + 1)`, `q > 0`) has `q = n λ + 1`. -/
theorem affine_card {q n : ℕ} (hR : IsRDS R N lam) (hRc : R.card = q) (hNc : N.card = n)
    (hG : Fintype.card G = n * (q + 1)) (hq : 0 < q) : q = n * lam + 1 := by
  have h := hR.card_sq
  rw [hRc, hNc, hG] at h
  push_cast at h
  have h' : (q : ℤ) * q = q * (n * lam + 1) := by linarith
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have := mul_left_cancel₀ hq' h'
  exact_mod_cast this

end IsRDS

end SignedDifferenceSets
