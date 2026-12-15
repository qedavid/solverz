module

public import SignedDifferenceSets.IndexQ
public import SignedDifferenceSets.Confinement

/-!
# Rule Q, the plain bound L0 (round 4, review R88)

`D` an SDS on a finite abelian `G`, `P = {i g : i < m}` with `m g = 0` and `i g ≠ 0` for
`0 < i < m`, and `S x = ∑_{i<m} D (x + i g)` the sum over the coset `x + P`. Summing the
autocorrelation over `P` (Q1) gives `∑ₓ D x S x = n + m λ`, so `f x = m D(x)² − D x S x` has
`∑ₓ f x = (m − 1) n`. Over one coset `∑ f = m M − S²`: `0` on a constant coset and at most
`m² − 1` for odd `m` (`delta_le`). If `D` is fixed by the multipliers `us`, the coset of `x`
is constant when every `x + i g` is some `u x` (`Forced`), and averaging over `P` gives
`m (m − 1) n ≤ #{x not forced} (m² − 1)` (`mul_le_unforced`). `QRow` checks a row by
`decide +kernel` with C9's multipliers; `not_hasSDS_of_qRow`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace RuleQ

open Finset OrbitSearch IndexQ

section Coset

variable {G : Type*} [AddCommGroup G] {k : ℕ} {lam : ℤ} {D : G → SignType}

/-- The sum of `D` over the coset `x + P`, `P = {i g : i < m}`. -/
def cosetSum (D : G → SignType) (g : G) (m : ℕ) (x : G) : ℤ :=
  ∑ i ∈ range m, (D (x + i • g) : ℤ)

/-- A sum over a coset of `P` does not depend on the base point: `x + j g` gives the same. -/
theorem sum_range_add_nsmul {g : G} {m : ℕ} (hm : m • g = 0) (F : G → ℤ) (j : ℕ) (x : G) :
    ∑ i ∈ range m, F (x + j • g + i • g) = ∑ i ∈ range m, F (x + i • g) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have h1 : ∑ i ∈ range m, F (x + g + i • g) = ∑ i ∈ range m, F (x + i • g) := by
      have e : ∑ i ∈ range m, F (x + g + i • g) = ∑ i ∈ range m, F (x + (i + 1) • g) :=
        sum_congr rfl fun i _ => by rw [succ_nsmul]; abel_nf
      have h2 := sum_range_succ (fun i => F (x + i • g)) m
      have h3 := sum_range_succ' (fun i => F (x + i • g)) m
      simp only [hm, add_zero, zero_nsmul] at h2 h3
      rw [e]
      linarith
    rw [show x + (j + 1) • g = x + g + j • g by rw [succ_nsmul]; abel, ih (x + g), h1]

theorem cosetSum_add {g : G} {m : ℕ} (hm : m • g = 0) (j : ℕ) (x : G) :
    cosetSum D g m (x + j • g) = cosetSum D g m x :=
  sum_range_add_nsmul hm (fun y => (D y : ℤ)) j x

/-- Q1: `∑ₓ D x S x = n + m λ`. -/
theorem sum_mul_cosetSum [Fintype G] (hD : IsSDS k lam D) {g : G} {m : ℕ} (hm0 : 0 < m)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) :
    ∑ x, (D x : ℤ) * cosetSum D g m x = ((k : ℤ) - lam) + m * lam := by
  classical
  simp only [cosetSum, mul_sum]
  rw [sum_comm, sum_congr rfl fun i _ => hD.autocorr (i • g), sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro i hi hi0
    simp only [hord i (Nat.pos_of_ne_zero hi0) (mem_range.1 hi), ↓reduceIte]
  · intro h
    exact absurd (mem_range.2 hm0) h

theorem sum_mul_self [Fintype G] (hD : IsSDS k lam D) : ∑ x, (D x : ℤ) * D x = k := by
  classical
  have h := hD.autocorr 0
  simp only [add_zero, ↓reduceIte, sub_add_cancel] at h
  exact h

/-- The per-element term `m D(x)² − D x S x`. -/
def term (D : G → SignType) (g : G) (m : ℕ) (x : G) : ℤ :=
  m * ((D x : ℤ) * D x) - D x * cosetSum D g m x

theorem sum_term [Fintype G] (hD : IsSDS k lam D) {g : G} {m : ℕ} (hm0 : 0 < m)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) :
    ∑ x, term D g m x = ((m : ℤ) - 1) * ((k : ℤ) - lam) := by
  simp only [term, sum_sub_distrib, ← mul_sum, sum_mul_self hD, sum_mul_cosetSum hD hm0 hord]
  ring

/-- The terms over one coset: `m M − S²` with `M = ∑ D²`, `S = ∑ D` over the coset. -/
theorem sum_term_coset {g : G} {m : ℕ} (hm : m • g = 0) (x : G) :
    ∑ i ∈ range m, term D g m (x + i • g) =
      m * ∑ i ∈ range m, (D (x + i • g) : ℤ) * D (x + i • g) -
        cosetSum D g m x * cosetSum D g m x := by
  simp only [term, sum_sub_distrib, ← mul_sum, cosetSum_add hm, ← sum_mul]
  rfl

/-- Odd `m`: the terms over one coset sum to at most `m² − 1` (`delta_le`). -/
theorem sum_term_coset_le {g : G} {m : ℕ} (hm : m • g = 0) (hodd : Odd m) (x : G) :
    ∑ i ∈ range m, term D g m (x + i • g) ≤ (m : ℤ) * m - 1 := by
  rw [sum_term_coset hm]
  have h := Confinement.delta_le (range m) (fun i => (D (x + i • g) : ℤ))
    (fun i => by cases D (x + i • g) <;> simp) (by rwa [card_range])
  simpa only [card_range, cosetSum] using h

/-- A constant coset contributes `0`. -/
theorem sum_term_coset_const {g : G} {m : ℕ} (hm : m • g = 0) {x : G}
    (hc : ∀ i ∈ range m, D (x + i • g) = D x) :
    ∑ i ∈ range m, term D g m (x + i • g) = 0 := by
  have e1 : ∀ i ∈ range m, (D (x + i • g) : ℤ) = D x := fun i hi => by rw [hc i hi]
  have e2 : ∀ i ∈ range m, (D (x + i • g) : ℤ) * D (x + i • g) = D x * D x :=
    fun i hi => by rw [hc i hi]
  rw [sum_term_coset hm, cosetSum, sum_congr rfl e1, sum_congr rfl e2]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

/-- `x` is forced: every `x + i g` (`i < m`) is `u x` for some `u ∈ us`. -/
def Forced (us : List ℕ) (g : G) (m : ℕ) (x : G) : Prop :=
  ∀ i ∈ List.range m, ∃ u ∈ us, u • x = x + i • g

instance [DecidableEq G] (us : List ℕ) (g : G) (m : ℕ) : DecidablePred (Forced us g m) :=
  fun x => by unfold Forced; infer_instance

/-- Rule Q's plain bound: `m (m − 1) n ≤ #{x not forced} (m² − 1)` for odd `m`. -/
theorem mul_le_unforced [Fintype G] [DecidableEq G] (hD : IsSDS k lam D) {g : G} {m : ℕ}
    (hm : m • g = 0)
    (hord : ∀ i, 0 < i → i < m → i • g ≠ 0) (hodd : Odd m) (us : List ℕ)
    (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) :
    (m : ℤ) * ((m - 1) * ((k : ℤ) - lam)) ≤
      ((univ.filter fun x : G => ¬ Forced us g m x).card : ℤ) * ((m : ℤ) * m - 1) := by
  have hm0 : 0 < m := hodd.pos
  rw [← sum_term hD hm0 hord, mul_sum]
  have havg : ∑ x, (m : ℤ) * term D g m x = ∑ x, ∑ i ∈ range m, term D g m (x + i • g) := by
    rw [sum_comm, sum_congr rfl fun i _ => Fintype.sum_equiv (Equiv.addRight (i • g))
      (fun x => term D g m (x + i • g)) (term D g m) fun _ => rfl, sum_const, card_range,
      nsmul_eq_mul, mul_sum]
  rw [havg, natCast_card_filter, sum_mul]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · rw [zero_mul, sum_term_coset_const hm fun i hi => ?_]
    obtain ⟨u, hu, hux⟩ := h i (List.mem_range.2 (mem_range.1 hi))
    rw [← hux, hfix u hu]
  · rw [one_mul]
    exact sum_term_coset_le hm hodd x

end Coset

/-! ### The count on numbered elements -/

section Indexed

variable {G : Type*} [AddCommGroup G] [Indexed G]

/-- Whether the number `y` is forced (through `mulIdx`, `add`), `g` the generator's number. -/
def forcedIdx (add : ℕ → ℕ → ℕ) (us : List ℕ) (g m y : ℕ) : Bool :=
  (List.range m).all fun i => us.any fun u => mulIdx add y u u == add y (mulIdx add g i i)

/-- The numbers `y < v` that are not forced. -/
def unforcedCount (v : ℕ) (add : ℕ → ℕ → ℕ) (us : List ℕ) (g m : ℕ) : ℕ :=
  countTo (fun y => !forcedIdx add us g m y) v

theorem forcedIdx_iff (us : List ℕ) (g : G) (m : ℕ) (x : G) :
    forcedIdx (Indexed.addIdx G) us (Indexed.equiv g) m (Indexed.equiv x) = true ↔
      Forced us g m x := by
  simp only [forcedIdx, Forced, List.all_eq_true, List.any_eq_true, beq_iff_eq]
  refine forall₂_congr fun i _ => exists_congr fun u => and_congr_right fun _ => ?_
  rw [← Indexed.equiv_nsmul x u u le_rfl, ← Indexed.equiv_nsmul g i i le_rfl,
    ← Indexed.equiv_add, Fin.val_inj, Equiv.apply_eq_iff_eq]

variable [Fintype G]

theorem unforcedCount_eq [DecidableEq G] (us : List ℕ) (g : G) (m : ℕ) :
    unforcedCount (Indexed.size G) (Indexed.addIdx G) us (Indexed.equiv g) m =
      (univ.filter fun x : G => ¬ Forced us g m x).card := by
  classical
  rw [unforcedCount, countTo_eq]
  symm
  refine card_bij (fun x _ => (Indexed.equiv x : ℕ)) (fun x hx => ?_)
    (fun x _ y _ h => Indexed.equiv.injective (Fin.ext h)) (fun i hi => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_filter, mem_range, Bool.not_eq_true']
    refine ⟨(Indexed.equiv x).isLt, ?_⟩
    simpa [← Bool.not_eq_true, forcedIdx_iff] using hx
  · simp only [mem_filter, mem_range] at hi
    refine ⟨Indexed.equiv.symm ⟨i, hi.1⟩, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [← forcedIdx_iff]
    simpa using hi.2

/-- The kernel's check on `G`'s numbers: `g` has order `m` (odd) and the plain bound fails. -/
def qCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) : Bool :=
  g < v && mulIdx add g m m == 0 &&
    (List.range m).all (fun i => i == 0 || mulIdx add g i i != 0) && m % 2 == 1 &&
    decide ((unforcedCount v add us g m : ℤ) * ((m : ℤ) * m - 1) <
      (m : ℤ) * ((m - 1) * ((k : ℤ) - lam)))

/-- If `qCheck` holds on `G`'s numbers, no SDS on `G` is fixed by every `u ∈ us`. -/
theorem false_of_qCheck {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    (h : qCheck (Indexed.size G) (Indexed.addIdx G) k lam us g m = true) {D : G → SignType}
    (hD : IsSDS k lam D) (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) : False := by
  classical
  simp only [qCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hgv, hmg⟩, hordI⟩, hodd⟩, hlt⟩ := h
  set gG : G := Indexed.equiv.symm ⟨g, hgv⟩ with hgG
  have hge : (Indexed.equiv gG : ℕ) = g := by simp [hgG]
  have hidx (i : ℕ) : (Indexed.equiv (i • gG) : ℕ) = mulIdx (Indexed.addIdx G) g i i := by
    rw [Indexed.equiv_nsmul gG i i le_rfl, hge]
  have hm : m • gG = 0 := by
    apply Indexed.equiv.injective
    exact Fin.ext (by rw [hidx, hmg, Indexed.equiv_zero])
  have hord : ∀ i, 0 < i → i < m → i • gG ≠ 0 := by
    intro i hi0 him h0
    rcases hordI i (List.mem_range.2 him) with h1 | h1
    · omega
    · exact h1 (by rw [← hidx, h0, Indexed.equiv_zero])
  have hoddm : Odd m := Nat.odd_iff.2 hodd
  have hb := mul_le_unforced hD hm hord hoddm us hfix
  rw [← unforcedCount_eq us gG m, hge] at hb
  exact absurd hb (not_le.2 hlt)

end Indexed

/-! ### Rows -/

/-- `qCheck` on the row `Grp ms` (every factor positive), else `false`. -/
def qRowCheck (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) : Bool :=
  if h : ∀ d ∈ ms, 0 < d then
    @qCheck (@Indexed.size (Grp ms) _ (Grp.indexed ms h))
      (@Indexed.addIdx (Grp ms) _ (Grp.indexed ms h)) k lam us g m
  else false

theorem false_of_qRowCheck {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    (h : qRowCheck ms k lam us g m = true) [Fintype (Grp ms)] {D : Grp ms → SignType}
    (hD : IsSDS k lam D) (hfix : ∀ u ∈ us, ∀ x, D (u • x) = D x) : False := by
  unfold qRowCheck at h
  split_ifs at h with hms
  exact @false_of_qCheck _ _ (Grp.indexed ms hms) _ _ _ _ _ _ h _ hD hfix

/-- A row `Grp ms`, `k`, `λ` with C9's multipliers `us` (`C9List`) and the subgroup generated
by the element numbered `g`, of odd order `m`, on which the plain bound fails. -/
def QRow (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) : Prop :=
  C9List ms k lam us ∧ qRowCheck ms k lam us g m = true

instance (ms : List ℕ) (k : ℕ) (lam : ℤ) (us : List ℕ) (g m : ℕ) :
    Decidable (QRow ms k lam us g m) := by
  unfold QRow; infer_instance

/-- Rule Q, L0: a row meeting `QRow` has no SDS. C9 gives a translate fixed by every
`u ∈ us`, which breaks `mul_le_unforced`. -/
theorem not_hasSDS_of_qRow {ms : List ℕ} {k : ℕ} {lam : ℤ} {us : List ℕ} {g m : ℕ}
    (h : QRow ms k lam us g m) (inst : Fintype (Grp ms)) : ¬ @HasSDS (Grp ms) _ inst k lam := by
  rintro ⟨D, hD⟩
  obtain ⟨hc9, hq⟩ := h
  obtain ⟨a, hfix⟩ := exists_translate_fixed_list hc9 hD
  exact false_of_qRowCheck hq (hD.translate a) hfix

end RuleQ

end SignedDifferenceSets
