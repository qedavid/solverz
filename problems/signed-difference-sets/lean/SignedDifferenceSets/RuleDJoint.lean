module

public import SignedDifferenceSets.RuleD

/-!
# Rule D with the columns of the special coset joined (D + the line identity at `h₀`)

In rule D's setting (`RuleD.lean`) take, per direction `j`, the whole column
`c_j = F_j(·, h₀)` of the special coset `h₀` (`Δ(h₀) = d₁`): it is a valid column of mean `d₁`
whose gain at `h_j` and cost leave a total the other cosets reach (`dir_rest`). The line identity
on the slice `D(·, h₀)` (C40, `Tomography.sum_contract_lines`) gives at every point `u` of
`ZMod p × ZMod p`: `Σ_j c_j(L_j u) = p D(u, h₀) + p d₁`, so `Σ_j c_j(L_j u) − p d₁ ∈ {0, ±p}`.
`jsearch` runs through the options of the `p + 1` directions (`opts`) with this test at all `p²`
points and the congruence `Σ D ≡ p m Σ ε (mod p²)`; `jointCheck` closes a case by rule D's
`signsOK` or by an empty `jsearch`. `not_hasSDS_joint` closes the row.
-/

@[expose] public section

open Finset

namespace SignedDifferenceSets.RuleD

open Tomography CosetOwnership

/-! ### The search (decidable) -/

/-- The columns of mean `d`: length `p`, entries in `[-p, p]` congruent mod `p`, sum `p d`. -/
def cols (p : ℕ) (d : ℤ) : List (List ℤ) :=
  (List.range p).flatMap fun r : ℕ => (allLists (vals p r) p).filter fun l => l.sum == p * d

/-- The cost `Σ (z − d)²` of a column. -/
def cost (d : ℤ) (l : List ℤ) : ℤ := (l.map fun z => (z - d) * (z - d)).sum

/-- The options at the coset `h₀`: a sign and a column whose gain at some position and cost
leave a total that the other cosets reach. -/
def opts (p m N : ℕ) (C d0 d1 : ℤ) : List (ℤ × List ℤ) :=
  (cols p d1).flatMap fun l => ([1, -1] : List ℤ).filterMap fun e =>
    if (List.range p).any (fun i => decide ((e * ((p : ℤ) - 1) * m - (l.getD i 0 - d1),
        C - cost d1 l) ∈ reachN (types p d0) C (N - 1))) then some (e, l) else none

/-- Adds direction `L`'s column at every point `x < p²` (`gOf p x`). -/
def addCol (p L : ℕ) (acc col : List ℤ) : List ℤ :=
  acc.mapIdx fun x v => v + col.getD (lineIdx p L x) 0

/-- A completed choice: the congruence and `Σ_j c_j − p d₁ ∈ {0, ±p}` at every point. -/
def leafOK (p m : ℕ) (t d1 S : ℤ) (acc : List ℤ) : Bool :=
  (t - p * m * S) % (p * p) == 0 &&
    acc.all fun v => v - p * d1 == -p || v - p * d1 == 0 || v - p * d1 == p

/-- `true` when no choice of options for the directions `L, …, L + r − 1` completes `acc`. -/
def jsearch (p m : ℕ) (t d1 : ℤ) (O : List (ℤ × List ℤ)) : ℕ → ℕ → List ℤ → ℤ → Bool
  | 0, _, acc, S => !leafOK p m t d1 S acc
  | r + 1, L, acc, S => O.all fun o =>
      !((addCol p L acc o.2).all fun v => decide (|v - p * d1| ≤ p + r * p)) ||
        jsearch p m t d1 O r (L + 1) (addCol p L acc o.2) (S + o.1)

/-- One case: rule D's signs, or the joined columns at `h₀`. -/
def jointCase (p m N : ℕ) (C t e0 : ℤ) : Bool :=
  if (t - e0 * p * m) % N = 0 ∧ (t - e0 * p * m) / N % p = 0 then
    let d0 := (t - e0 * p * m) / N / p
    signsOK p m N C t d0 (d0 + e0 * m) ||
      jsearch p m t (d0 + e0 * m) (opts p m N C d0 (d0 + e0 * m)) (p + 1) 0
        (List.replicate (p * p) 0) 0
  else true

/-- The row check (`ruleDCheck` with `jointCase`). -/
def jointCheck (p m N k : ℕ) (lam s C : ℤ) : Bool :=
  decide (0 ≤ s) && decide (s * s = k + lam * ((p * p * N : ℕ) - 1)) &&
    decide (p * C = p * (k + lam * (p - 1)) - (k + lam * (p * p - 1))) &&
    jointCase p m N C s 1 && jointCase p m N C s (-1) && jointCase p m N C (-s) 1 &&
    jointCase p m N C (-s) (-1)

/-! ### Soundness of the search -/

theorem length_addCol (p L : ℕ) (acc col : List ℤ) : (addCol p L acc col).length = acc.length :=
  List.length_mapIdx

theorem getD_addCol (p L : ℕ) (acc col : List ℤ) {x : ℕ} (hx : x < acc.length) :
    (addCol p L acc col).getD x 0 = acc.getD x 0 + col.getD (lineIdx p L x) 0 := by
  simp [addCol, List.getD_eq_getElem?_getD, hx]

theorem all_of_getD {acc : List ℤ} {P : ℤ → Bool} (h : ∀ x < acc.length, P (acc.getD x 0)) :
    acc.all P = true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.1 hv
  have := h x hx
  rwa [List.getD_eq_getElem _ _ hx] at this

/-- No search leaf fails a choice that meets the tests. -/
theorem jsearch_false {p m : ℕ} {t d1 : ℤ} {O : List (ℤ × List ℤ)} (val : ℕ → ℕ → ℤ)
    (col : ℕ → List ℤ) (eps : ℕ → ℤ) (hO : ∀ L, (eps L, col L) ∈ O)
    (hval : ∀ L x, (col L).getD (lineIdx p L x) 0 = val L x) (hbd : ∀ L x, |val L x| ≤ p) :
    ∀ (r L : ℕ) (acc : List ℤ) (S : ℤ), acc.length = p * p →
      (∀ x < p * p, acc.getD x 0 + ∑ l ∈ range r, val (L + l) x - p * d1 = -p ∨
        acc.getD x 0 + ∑ l ∈ range r, val (L + l) x - p * d1 = 0 ∨
        acc.getD x 0 + ∑ l ∈ range r, val (L + l) x - p * d1 = p) →
      (t - p * m * (S + ∑ l ∈ range r, eps (L + l))) % (p * p) = 0 →
      jsearch p m t d1 O r L acc S = false := by
  intro r
  induction r with
  | zero =>
    intro L acc S hlen hpt hcong
    simp only [range_zero, sum_empty, add_zero] at hpt hcong
    have hA : acc.all (fun v => v - p * d1 == -p || v - p * d1 == 0 || v - p * d1 == p) = true := by
      refine all_of_getD fun x hx => ?_
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hpt x (by omega) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hl : leafOK p m t d1 S acc = true := by
      rw [leafOK, hA, Bool.and_true, beq_iff_eq]
      exact hcong
    rw [jsearch, hl]
    rfl
  | succ r ih =>
    intro L acc S hlen hpt hcong
    have hA : (addCol p L acc (col L)).all
        (fun v => decide (|v - p * d1| ≤ p + r * p)) = true := by
      refine all_of_getD fun x hx => ?_
      rw [length_addCol] at hx
      rw [getD_addCol _ _ _ _ hx, hval]
      have h := hpt x (by omega)
      rw [sum_range_succ'] at h
      have hrest : |∑ l ∈ range r, val (L + (l + 1)) x| ≤ r * p := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have := sum_le_sum (s := range r) fun l (_ : l ∈ range r) => hbd (L + (l + 1)) x
        simpa using this
      simp only [decide_eq_true_eq]
      simp only [add_zero] at h
      rw [abs_le] at hrest ⊢
      constructor <;> rcases h with h | h | h <;> nlinarith
    have hJ : jsearch p m t d1 O r (L + 1) (addCol p L acc (col L)) (S + eps L) = false := by
      refine ih (L + 1) _ _ (by rw [length_addCol, hlen]) (fun x hx => ?_) ?_
      · rw [getD_addCol _ _ _ _ (by omega), hval]
        have h := hpt x hx
        rw [sum_range_succ'] at h
        simp only [add_zero] at h
        have e : ∑ l ∈ range r, val (L + 1 + l) x = ∑ l ∈ range r, val (L + (l + 1)) x :=
          sum_congr rfl fun l _ => by rw [add_assoc, add_comm 1 l]
        rw [e]
        rcases h with h | h | h
        · left; linarith
        · right; left; linarith
        · right; right; linarith
      · rw [sum_range_succ'] at hcong
        have e : ∑ l ∈ range r, eps (L + 1 + l) = ∑ l ∈ range r, eps (L + (l + 1)) :=
          sum_congr rfl fun l _ => by rw [add_assoc, add_comm 1 l]
        rw [e]
        simp only [add_zero] at hcong
        rw [← hcong]
        congr 1
        ring
    rw [jsearch, List.all_eq_false]
    refine ⟨(eps L, col L), hO L, fun h => ?_⟩
    dsimp only at h
    rw [hA, hJ] at h
    exact absurd h (by decide)

/-! ### The row -/

variable {p : ℕ} [hp : Fact p.Prime]

/-- A column as a list. -/
def colList (a : ZMod p → ℤ) : List ℤ := (List.range p).map fun i : ℕ => a (i : ZMod p)

theorem sum_colList (a : ZMod p → ℤ) (f : ℤ → ℤ) : ((colList a).map f).sum = ∑ j, f (a j) := by
  rw [colList, List.map_map, sum_zmod_eq_sum_range, ← sum_map_range]
  rfl

theorem getD_colList (a : ZMod p → ℤ) {i : ℕ} (hi : i < p) :
    (colList a).getD i 0 = a (i : ZMod p) := by
  simp [colList, List.getD_eq_getElem?_getD, hi]

theorem colList_mem_cols (a : ZMod p → ℤ) (d : ℤ) (hab : ∀ j, |a j| ≤ p)
    (hc : ∀ j, (p : ℤ) ∣ a j - a 0) (hs : ∑ j, a j = p * d) : colList a ∈ cols p d := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  set r : ℕ := (a 0 % p).toNat with hr
  have hr' : (r : ℤ) = a 0 % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  have hrp : r < p := by
    have := Int.emod_lt_of_pos (a 0) hp0
    omega
  have hmem : ∀ x ∈ colList a, x ∈ vals p r := by
    intro x hx
    rw [colList, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    have hb := abs_le.1 (hab (i : ZMod p))
    simp only [vals, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
    refine ⟨⟨(a (i : ZMod p) + p).toNat, by omega, by omega⟩, ?_⟩
    rw [hr']
    obtain ⟨c, hc'⟩ := hc (i : ZMod p)
    have : a (i : ZMod p) - a 0 % p = p * c + p * (a 0 / p) := by
      have := Int.emod_add_ediv_mul (a 0) p
      linear_combination hc' - this
    rw [this, ← mul_add, Int.mul_emod_right]
  have hall := mem_allLists (vals p r) p (colList a) (by simp [colList]) hmem
  have hls : (colList a).sum = p * d := by
    have := sum_colList a id
    simp only [List.map_id] at this
    rw [this]
    exact hs
  simp only [cols, List.mem_flatMap, List.mem_range, List.mem_filter, beq_iff_eq]
  exact ⟨r, hrp, hall, hls⟩

variable {W : Type} [AddCommGroup W] [Fintype W] [DecidableEq W]

theorem cW_eq_sum_slice (D : (ZMod p × ZMod p) × W → SignType) (w : W) :
    cW D w = ∑ y, (D (y, w) : ℤ) := by
  rw [cW, contract, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [DecidableEq W] in
/-- Rule D with the joined columns of the special coset: no SDS when `jointCheck` holds. -/
theorem not_hasSDS_joint {k : ℕ} {lam : ℤ} {m : ℕ} {s C : ℤ}
    (hn : (k : ℤ) - lam = p ^ 2 * m ^ 2) (hm0 : 0 < m)
    (hpm : ¬ (p : ℤ) ∣ m) {i : ℕ} (hi : 0 < i) (hc : ∀ x : W, p ^ i • x = -x)
    (hcert : CycloFacts p 1)
    (hscW : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : W, r ^ i • x = -x)
    (hcopW : IsCoprime (Fintype.card W : ℤ) ((p : ℤ) * m))
    (hscP : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ m → ∃ i, 0 < i ∧ ∀ x : ZMod p, r ^ i • x = -x)
    (hW : 2 ≤ Fintype.card W)
    (hchk : jointCheck p m (Fintype.card W) k lam s C = true) :
    ¬ HasSDS ((ZMod p × ZMod p) × W) k lam := by
  classical
  rintro ⟨D, hD⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp only [jointCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨-, hs2⟩, hC⟩, c1⟩, c2⟩, c3⟩, c4⟩ := hchk
  obtain ⟨d0, h0, e0, he0, hX, ht⟩ :=
    exists_rigid hD hn hm0 hpm hi hc hcert hscW hcopW hW
  set d1 := d0 + e0 * m with hd1
  have hdir := fun j => dir_rest hD hn hm0 hpm hi hc hcert hscP hC hX j
  choose ε bj hj hε hbj hzb hR using hdir
  simp only [← hd1] at hR
  have hcong := fun j => lines_congr hD ⟨m ^ 2, hn⟩ hi hc hcert j
  have hcolsum (j : ℕ) : ∑ a, lines D j h0 a = p * d1 := by
    rw [← cW_eq_sum D j, hX, hd1]
    simp only [↓reduceIte]
    ring
  have hfeas (j : ℕ) : (ε j * ((p : ℤ) - 1) * m, C) ∈
      step (reachN (types p d0) C (Fintype.card W - 1)) (types p d1) C := by
    have hT := mem_types (lines D j h0) d1 (abs_lines_le D j h0) (hcong j h0)
      (hcolsum j) (hj j)
    have := mem_step (C := C) (hR j) hT (by simp)
    simpa only [sub_add_cancel] using this
  have hsq := sq_dvd_sub D ε bj hbj hzb
  have hcase : jointCase p m (Fintype.card W) C (∑ x, (D x : ℤ)) e0 = true := by
    rcases sum_eq_or D hD hs2 with h | h <;> rcases he0 with h' | h' <;> rw [h, h'] <;>
      assumption
  -- unfold the case
  have hN0 : (Fintype.card W : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hnum : (∑ x, (D x : ℤ)) - e0 * p * m = Fintype.card W * (p * d0) := by rw [ht]; ring
  have hdiv : ((∑ x, (D x : ℤ)) - e0 * p * m) / Fintype.card W = p * d0 := by
    rw [hnum, Int.mul_ediv_cancel_left _ hN0]
  have hcond : ((∑ x, (D x : ℤ)) - e0 * p * m) % Fintype.card W = 0 ∧
      ((∑ x, (D x : ℤ)) - e0 * p * m) / Fintype.card W % p = 0 :=
    ⟨by rw [hnum]; exact Int.mul_emod_right _ _, by rw [hdiv]; exact Int.mul_emod_right _ _⟩
  simp only [jointCase, hcond, and_self, ↓reduceIte] at hcase
  simp only [hdiv, Int.mul_ediv_cancel_left _ hp0, Bool.or_eq_true] at hcase
  rcases hcase with hs | hs
  · exact false_of_signsOK hs ε hε hfeas hsq
  -- the joined columns
  set col : ℕ → List ℤ := fun j => colList (lines D j h0) with hcol
  set val : ℕ → ℕ → ℤ := fun j x => lines D j h0 (lineMap p j (gOf p x)) with hvaldef
  have hval (j x : ℕ) : (col j).getD (lineIdx p j x) 0 = val j x := by
    rw [hcol, getD_colList _ (lineIdx_lt hp.out.pos j x), lineIdx_cast]
  have hO (j : ℕ) : (ε j, col j) ∈ opts p m (Fintype.card W) C d0 d1 := by
    simp only [opts, List.mem_flatMap, List.mem_filterMap]
    refine ⟨col j, colList_mem_cols _ d1 (abs_lines_le D j h0) (hcong j h0) (hcolsum j),
      ε j, by rcases hε j with h | h <;> simp [h], ?_⟩
    have hany : (List.range p).any (fun i => decide ((ε j * ((p : ℤ) - 1) * m -
        ((col j).getD i 0 - d1), C - cost d1 (col j)) ∈
          reachN (types p d0) C (Fintype.card W - 1))) = true := by
      rw [List.any_eq_true]
      refine ⟨(hj j).val, List.mem_range.2 (ZMod.val_lt _), ?_⟩
      rw [decide_eq_true_eq, hcol, getD_colList _ (ZMod.val_lt _), ZMod.natCast_zmod_val, cost,
        sum_colList]
      exact hR j
    simp only [hany, ↓reduceIte]
  have hbd (j x : ℕ) : |val j x| ≤ p := abs_lines_le D j h0 _
  have hpts (x : ℕ) : ∑ l ∈ range (p + 1), val (0 + l) x = p * (D (gOf p x, h0) : ℤ) + p * d1 := by
    simp only [zero_add, hvaldef]
    have := sum_contract_lines (fun u => D (u, h0)) (gOf p x)
    simp only [contract_slice] at this
    rw [this, ← cW_eq_sum_slice, hX, hd1]
    simp only [↓reduceIte]
    ring
  have hfalse := jsearch_false (t := ∑ x, (D x : ℤ)) (d1 := d1) (m := m) val col ε hO hval hbd
    (p + 1) 0
    (List.replicate (p * p) 0) 0 (by simp) (fun x hx => by
      rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_replicate, zero_add, hpts]
      generalize D (gOf p x, h0) = z
      cases z <;> simp)
    (by
      simp only [zero_add]
      exact Int.emod_eq_zero_of_dvd (by rwa [← sq]))
  rw [hfalse] at hs
  exact Bool.false_ne_true hs

end SignedDifferenceSets.RuleD
