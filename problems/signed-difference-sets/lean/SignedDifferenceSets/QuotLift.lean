module

public import SignedDifferenceSets.ChannelJoin
public import SignedDifferenceSets.ChannelMultiplierPow
public import SignedDifferenceSets.EvenContraction
public import SignedDifferenceSets.LiftSearch

/-!
# Lifting multiplier-fixed vectors through quotient lists (R93)

A vector `f` on `H`, constant on the cycles of `x ↦ t x`, with `|f| ≤ C`, `Σ f² = Q` and
correlation `T` at every shift, has on each quotient `H → H'` coset sums `Y` that are again
`t`-fixed and meet `VecDemands` there, so `Y` lies in a short list (`halfListCheck` on `H'`).
`go` searches `f` class by class (largest first) with the coset sums of one or more quotients
prescribed: each partition keeps per coset the sum still to place and the number of points still
open, and cuts by Cauchy–Schwarz per coset, `Σ_cosets ⌈d²/u⌉ ≤ Q − Σ f²` so far (`okP`). A
complete choice must lie in `L` or miss `T` at a shift (`go_sound`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace QuotLift

open CosetSearch OrbitSearch

/-! ### The search

A cell `(D, U)` holds the sum `d = D − OFF` still to place in its coset (offset into ℕ) and the
number `U` of points still open there. Everything the kernel evaluates is `Nat` arithmetic. -/

/-- `⌈d² / U⌉` for the cell `(D, U)`, `d = D − OFF`; `big` when `U = 0 ≠ d`. -/
def csN (big OFF D : ℕ) : ℕ → ℕ
  | 0 => cond (Nat.beq D OFF) 0 big
  | u + 1 => Nat.div (Nat.add (Nat.mul (ndist D OFF) (ndist D OFF)) u) (Nat.add u 1)

/-- `Σ csN` over the cells of a partition. -/
def need (big OFF : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | du :: cells => Nat.add (csN big OFF du.1 du.2) (need big OFF cells)

/-- One class of shifted value `u` (value `u − C`) with multiplicities `m` per coset leaves each
cell `(D + m C − m u, U − m)`. -/
def subCells (C u : ℕ) : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | du :: cells, m :: ms =>
    (Nat.sub (Nat.add du.1 (Nat.mul m C)) (Nat.mul m u), Nat.sub du.2 m) :: subCells C u cells ms
  | _, _ => []

/-- `subCells` on every partition. -/
def stepP (C u : ℕ) : List (List (ℕ × ℕ)) → List (List ℕ) → List (List (ℕ × ℕ))
  | cells :: P, m :: ms => subCells C u cells m :: stepP C u P ms
  | _, _ => []

/-- Every partition's bound fits in `room`. -/
def okP (big OFF room : ℕ) : List (List (ℕ × ℕ)) → Bool
  | [] => true
  | cells :: P => Nat.ble (need big OFF cells) room && okP big OFF room P

/-- Every choice of shifted values on the classes `cls` (root, size; multiplicities per coset of
each partition) after the reversed values `pre`, with weighted squares `sq` and cells `P`, that
meets the demands lies in `L` or misses `T` at a shift of `Ws`. -/
def go (Ws : List (List (List ℕ))) (C Q : ℕ) (T : ℤ) (L : List (List ℕ)) (OFF : ℕ) :
    List ((ℕ × ℕ) × List (List ℕ)) → List ℕ → ℕ → List (List (ℕ × ℕ)) → Bool
  | [], pre, sq, _ => !Nat.beq sq Q || leafKilledN Ws T C pre.reverse || L.contains pre.reverse
  | ((_, z), ms) :: cls, pre, sq, P =>
    allNat (fun u =>
      let sq' := Nat.add sq (Nat.mul z (Nat.mul (ndist C u) (ndist C u)))
      let P' := stepP C u P ms
      !Nat.ble sq' Q || !okP (Nat.add Q 1) OFF (Nat.sub Q sq') P' ||
        go Ws C Q T L OFF cls (u :: pre) sq' P')
      0 (Nat.add (Nat.mul 2 C) 1)

/-! ### Soundness of the search -/

/-- The classes of partition `i`: each root with its multiplicities per coset there. -/
def partCls (i : ℕ) (cls : List ((ℕ × ℕ) × List (List ℕ))) : List (ℕ × List ℕ) :=
  cls.map fun c => (c.1.1, c.2.getD i [])

/-- Coset `k` of a partition: each root with its multiplicity there. -/
def cellCls (k : ℕ) (rest : List (ℕ × List ℕ)) : List (ℕ × ℕ) :=
  rest.map fun c => (c.1, c.2.getD k 0)

/-- The cells hold what the classes `rest` still place in each coset: `C B + Σ m τ`, `Σ m ≤ B`. -/
def CellsInv (τ : ℕ → ℤ) (C B : ℕ) (rest : List (ℕ × List ℕ)) (len : ℕ)
    (cells : List (ℕ × ℕ)) : Prop :=
  cells.length = len ∧ ∀ k < len,
    ((cells.getD k (0, 0)).1 : ℤ) = C * B + wsum τ (cellCls k rest) ∧
      (cells.getD k (0, 0)).2 = wsumN (fun _ => 1) (cellCls k rest) ∧
      wsumN (fun _ => 1) (cellCls k rest) ≤ B

/-- Every partition's cells hold what the classes `cls` still place. -/
def PInv (τ : ℕ → ℤ) (C B : ℕ) (cls : List ((ℕ × ℕ) × List (List ℕ))) (lens : List ℕ)
    (P : List (List (ℕ × ℕ))) : Prop :=
  P.length = lens.length ∧
    ∀ i < lens.length, CellsInv τ C B (partCls i cls) (lens.getD i 0) (P.getD i [])

/-- Each class has one multiplicity list per partition, of the partition's length, summing to
its size. -/
def WF (cls : List ((ℕ × ℕ) × List (List ℕ))) (lens : List ℕ) : Prop :=
  ∀ c ∈ cls, c.2.length = lens.length ∧
    ∀ i < lens.length, (c.2.getD i []).length = lens.getD i 0 ∧ (c.2.getD i []).sum = c.1.2

theorem length_subCells (C u : ℕ) : ∀ (cells : List (ℕ × ℕ)) (m : List ℕ),
    (subCells C u cells m).length = min cells.length m.length
  | [], _ => by simp [subCells]
  | _ :: _, [] => by simp [subCells]
  | _ :: cells, _ :: m => by
    simp [subCells, length_subCells C u cells m, Nat.succ_min_succ]

theorem getD_subCells (C u : ℕ) : ∀ (cells : List (ℕ × ℕ)) (m : List ℕ) (k : ℕ),
    k < cells.length → k < m.length →
      (subCells C u cells m).getD k (0, 0) =
        ((cells.getD k (0, 0)).1 + m.getD k 0 * C - m.getD k 0 * u,
          (cells.getD k (0, 0)).2 - m.getD k 0)
  | [], _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | _ :: _, _ :: _, 0, _, _ => by simp [subCells, Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
  | _ :: cells, _ :: m, k + 1, h1, h2 => by
    simp only [subCells, List.getD_cons_succ]
    exact getD_subCells C u cells m k (by simpa using h1) (by simpa using h2)

/-- A weighted sum of values bounded by `C` is bounded by `C` times the weight. -/
theorem abs_wsum_le (τ : ℕ → ℤ) {C : ℕ} :
    ∀ l : List (ℕ × ℕ), (∀ cz ∈ l, |τ cz.1| ≤ C) → |wsum τ l| ≤ C * wsumN (fun _ => 1) l
  | [], _ => by simp [wsum, wsumN]
  | (r, z) :: l, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have ih := abs_wsum_le τ l h.2
    simp only [wsum, wsumN, mul_one, Nat.cast_add]
    calc |(z : ℤ) * τ r + wsum τ l| ≤ |(z : ℤ) * τ r| + |wsum τ l| := abs_add_le _ _
      _ ≤ z * C + C * wsumN (fun _ => 1) l := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg z)]
          exact add_le_add (mul_le_mul_of_nonneg_left h.1 (Int.natCast_nonneg z)) ih
      _ = C * (z + wsumN (fun _ => 1) l) := by ring

theorem CellsInv.step {τ : ℕ → ℤ} {C B r : ℕ} {m : List ℕ} {rest : List (ℕ × List ℕ)}
    {len : ℕ} {cells : List (ℕ × ℕ)} (h : CellsInv τ C B ((r, m) :: rest) len cells)
    (hm : m.length = len) (hc : ∀ c ∈ (r, m) :: rest, |τ c.1| ≤ C) :
    CellsInv τ C B rest len (subCells C (shiftVal C (τ r)) cells m) := by
  obtain ⟨hl, hcell⟩ := h
  have hr : |τ r| ≤ C := hc _ List.mem_cons_self
  have hu := natCast_shiftVal hr
  refine ⟨by rw [length_subCells, hl, hm, min_self], fun k hk => ?_⟩
  rw [getD_subCells _ _ _ _ _ (by omega) (by omega)]
  obtain ⟨hD, hU, hB⟩ := hcell k hk
  have e1 : cellCls k ((r, m) :: rest) = (r, m.getD k 0) :: cellCls k rest := rfl
  rw [e1] at hD hU hB
  simp only [wsum, wsumN, mul_one] at hD hU hB
  have hb := abs_wsum_le τ (cellCls k rest) (fun cz hcz => by
    simp only [cellCls, List.mem_map] at hcz
    obtain ⟨c, hc', rfl⟩ := hcz
    exact hc c (List.mem_cons_of_mem _ hc'))
  have hNB : wsumN (fun _ => 1) (cellCls k rest) ≤ B := by omega
  have hCN : (C : ℤ) * wsumN (fun _ => 1) (cellCls k rest) ≤ C * B :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hNB) (Int.natCast_nonneg C)
  have hW := neg_abs_le (wsum τ (cellCls k rest))
  have hle : m.getD k 0 * shiftVal C (τ r) ≤ (cells.getD k (0, 0)).1 + m.getD k 0 * C := by
    have : ((m.getD k 0 * shiftVal C (τ r) : ℕ) : ℤ) ≤
        (((cells.getD k (0, 0)).1 + m.getD k 0 * C : ℕ) : ℤ) := by
      push_cast
      rw [hu, hD]
      linarith
    exact_mod_cast this
  refine ⟨?_, by omega, hNB⟩
  rw [Nat.cast_sub hle]
  push_cast
  rw [hu, hD]
  ring

theorem length_stepP (C u : ℕ) : ∀ (P : List (List (ℕ × ℕ))) (ms : List (List ℕ)),
    (stepP C u P ms).length = min P.length ms.length
  | [], _ => by simp [stepP]
  | _ :: _, [] => by simp [stepP]
  | _ :: P, _ :: ms => by
    simp [stepP, length_stepP C u P ms, Nat.succ_min_succ]

theorem getD_stepP (C u : ℕ) : ∀ (P : List (List (ℕ × ℕ))) (ms : List (List ℕ)) (i : ℕ),
    i < P.length → i < ms.length →
      (stepP C u P ms).getD i [] = subCells C u (P.getD i []) (ms.getD i [])
  | [], _, _, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | _ :: _, _ :: _, 0, _, _ => by simp [stepP]
  | _ :: P, _ :: ms, i + 1, h1, h2 => by
    simp only [stepP, List.getD_cons_succ]
    exact getD_stepP C u P ms i (by simpa using h1) (by simpa using h2)

theorem PInv.step {τ : ℕ → ℤ} {C B : ℕ} {c : (ℕ × ℕ) × List (List ℕ)}
    {cls : List ((ℕ × ℕ) × List (List ℕ))} {lens : List ℕ} {P : List (List (ℕ × ℕ))}
    (h : PInv τ C B (c :: cls) lens P) (hwf : WF (c :: cls) lens)
    (hc : ∀ c' ∈ c :: cls, |τ c'.1.1| ≤ C) :
    PInv τ C B cls lens (stepP C (shiftVal C (τ c.1.1)) P c.2) := by
  obtain ⟨hl, hcell⟩ := h
  obtain ⟨hcl, hci⟩ := hwf c List.mem_cons_self
  refine ⟨by rw [length_stepP, hl, hcl, min_self], fun i hi => ?_⟩
  rw [getD_stepP _ _ _ _ _ (by omega) (by omega)]
  refine (hcell i hi).step (hci i hi).1 fun c' hc' => ?_
  simp only [List.mem_cons, List.mem_map] at hc'
  rcases hc' with rfl | ⟨c'', hc'', rfl⟩
  · exact hc c List.mem_cons_self
  · exact hc c'' (List.mem_cons_of_mem _ hc'')

theorem WF.tail {c : (ℕ × ℕ) × List (List ℕ)} {cls : List ((ℕ × ℕ) × List (List ℕ))}
    {lens : List ℕ} (h : WF (c :: cls) lens) : WF cls lens :=
  fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

theorem need_eq_sum (big OFF : ℕ) : ∀ cells : List (ℕ × ℕ),
    need big OFF cells = ∑ k ∈ Finset.range cells.length,
      csN big OFF (cells.getD k (0, 0)).1 (cells.getD k (0, 0)).2
  | [] => by simp [need]
  | _ :: cells => by
    rw [List.length_cons, Finset.sum_range_succ', need, need_eq_sum big OFF cells]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_eq]
    ring

theorem wsum_eq_zero_of_wsumN (τ : ℕ → ℤ) :
    ∀ l : List (ℕ × ℕ), wsumN (fun _ => 1) l = 0 → wsum τ l = 0
  | [], _ => rfl
  | (r, z) :: l, h => by
    simp only [wsumN, mul_one] at h
    simp only [wsum]
    rw [show z = 0 by omega, wsum_eq_zero_of_wsumN τ l (by omega)]
    simp

/-- Cauchy–Schwarz on one coset: `⌈d²/U⌉` is at most the squares the classes still place. -/
theorem csN_le (big OFF : ℕ) (τ : ℕ → ℤ) (l : List (ℕ × ℕ)) {D : ℕ}
    (hD : (D : ℤ) = OFF + wsum τ l) :
    csN big OFF D (wsumN (fun _ => 1) l) ≤
      wsumN (fun r => (τ r).natAbs * (τ r).natAbs) l := by
  have hcs := wsum_mul_wsum_le τ l
  have hnd : ndist D OFF = (wsum τ l).natAbs := by
    have : (ndist D OFF : ℤ) = ((wsum τ l).natAbs : ℤ) := by
      rw [natCast_ndist, hD, Int.natCast_natAbs, add_sub_cancel_left]
    exact_mod_cast this
  rcases hu : wsumN (fun _ => 1) l with _ | u
  · have h0 := wsum_eq_zero_of_wsumN τ l hu
    have : D = OFF := by rw [h0, add_zero] at hD; exact_mod_cast hD
    simp [csN, this]
  · have h1 : (wsum τ l).natAbs * (wsum τ l).natAbs ≤
        (u + 1) * wsumN (fun r => (τ r).natAbs * (τ r).natAbs) l := by
      have e : (((wsum τ l).natAbs * (wsum τ l).natAbs : ℕ) : ℤ) ≤
          (((u + 1) * wsumN (fun r => (τ r).natAbs * (τ r).natAbs) l : ℕ) : ℤ) := by
        rw [natCast_natAbs_sq, Nat.cast_mul, natCast_wsumN_sq, ← hu, natCast_wsumN_one]
        exact hcs
      exact_mod_cast e
    change (Nat.add (Nat.mul (ndist D OFF) (ndist D OFF)) u) / (Nat.add u 1) ≤ _
    simp only [Nat.add_eq, Nat.mul_eq, hnd]
    apply Nat.lt_succ_iff.1
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith

theorem sum_range_getD : ∀ m : List ℕ, ∑ k ∈ Finset.range m.length, m.getD k 0 = m.sum
  | [] => rfl
  | a :: m => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_range_getD m, List.sum_cons]
    ring

theorem sum_cellCls (F : ℕ → ℕ) (len : ℕ) : ∀ rest : List (ℕ × List ℕ),
    (∀ c ∈ rest, c.2.length = len) →
      ∑ k ∈ Finset.range len, wsumN F (cellCls k rest) =
        wsumN F (rest.map fun c => (c.1, c.2.sum))
  | [], _ => by simp [cellCls, wsumN]
  | (r, m) :: rest, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have ih := sum_cellCls F len rest h.2
    simp only [cellCls, List.map_cons, wsumN] at ih ⊢
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ih, ← h.1, sum_range_getD]

/-- The cut of a partition is sound: its `need` is at most the squares the classes place. -/
theorem need_le (big : ℕ) {τ : ℕ → ℤ} {C B : ℕ} {rest : List (ℕ × List ℕ)} {len : ℕ}
    {cells : List (ℕ × ℕ)} (h : CellsInv τ C B rest len cells)
    (hm : ∀ c ∈ rest, c.2.length = len) :
    need big (C * B) cells ≤
      wsumN (fun r => (τ r).natAbs * (τ r).natAbs) (rest.map fun c => (c.1, c.2.sum)) := by
  rw [need_eq_sum, h.1, ← sum_cellCls _ len rest hm]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hD, hU, -⟩ := h.2 k (Finset.mem_range.1 hk)
  rw [hU]
  exact csN_le big (C * B) τ _ (by rw [hD]; push_cast; ring)

theorem wsumN_partCls (F : ℕ → ℕ) {lens : List ℕ} {i : ℕ} (hi : i < lens.length) :
    ∀ cls : List ((ℕ × ℕ) × List (List ℕ)), WF cls lens →
      wsumN F ((partCls i cls).map fun c => (c.1, c.2.sum)) = wsumN F (cls.map Prod.fst)
  | [], _ => rfl
  | c :: cls, h => by
    have hc := ((h c List.mem_cons_self).2 i hi).2
    have ih := wsumN_partCls F hi cls h.tail
    simp only [partCls, List.map_cons, wsumN] at ih ⊢
    rw [hc, ih]

theorem okP_of_le {big OFF room : ℕ} :
    ∀ P : List (List (ℕ × ℕ)), (∀ cells ∈ P, need big OFF cells ≤ room) →
      okP big OFF room P = true
  | [], _ => rfl
  | cells :: P, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [okP, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨h.1, okP_of_le P h.2⟩

theorem okP_of_PInv (big : ℕ) {τ : ℕ → ℤ} {C B : ℕ} {cls : List ((ℕ × ℕ) × List (List ℕ))}
    {lens : List ℕ} {P : List (List (ℕ × ℕ))} (h : PInv τ C B cls lens P)
    (hwf : WF cls lens) :
    okP big (C * B) (wsumN (fun r => (τ r).natAbs * (τ r).natAbs) (cls.map Prod.fst)) P =
      true := by
  refine okP_of_le P fun cells hcells => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hcells
  have hi' : i < lens.length := h.1 ▸ hi
  have e : P.getD i [] = P[i] := by simp [List.getD_eq_getElem?_getD, hi]
  have hm : ∀ c ∈ partCls i cls, c.2.length = lens.getD i 0 := by
    intro c hc
    simp only [partCls, List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact ((hwf c' hc').2 i hi').1
  have := need_le big (e ▸ h.2 i hi') hm
  rwa [wsumN_partCls _ hi' cls hwf] at this

/-- `go` is sound: a choice `τ` on the classes whose squares sum to `Q` and whose cells the
partitions hold (offset `C B`) is in `L` or misses `T` at a shift of `Ws`. -/
theorem go_sound {Ws : List (List (List ℕ))} {C Q : ℕ} {T : ℤ} {L : List (List ℕ)} {B : ℕ}
    (τ : ℕ → ℤ) (lens : List ℕ) :
    ∀ (cls : List ((ℕ × ℕ) × List (List ℕ))) (pre : List ℕ) (sq : ℕ)
      (P : List (List (ℕ × ℕ))),
      go Ws C Q T L (C * B) cls pre sq P = true → WF cls lens → PInv τ C B cls lens P →
      (∀ c ∈ cls, |τ c.1.1| ≤ C) →
      sq + wsumN (fun r => (τ r).natAbs * (τ r).natAbs) (cls.map Prod.fst) = Q →
      leafKilled Ws T (unshift C (pre.reverse ++ cls.map fun c => shiftVal C (τ c.1.1))) =
          true ∨
        pre.reverse ++ cls.map (fun c => shiftVal C (τ c.1.1)) ∈ L
  | [], pre, sq, P, h, _, _, _, hq => by
    simp only [List.map_nil, wsumN, add_zero] at hq
    subst hq
    simp only [go, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      List.contains_iff_mem] at h
    simp only [List.map_nil, List.append_nil]
    rcases h with h | h
    · exact Or.inl (leafKilled_of_leafKilledN h)
    · exact Or.inr h
  | ((r, z), ms) :: cls, pre, sq, P, h, hwf, hP, hc, hq => by
    have hc0 := hc _ List.mem_cons_self
    simp only at hc0
    have hnd := ndist_shiftVal hc0
    have hu2 := shiftVal_le hc0
    simp only [List.map_cons, wsumN] at hq
    simp only [go, allNat_iff] at h
    have h' := h (shiftVal C (τ r)) (Nat.zero_le _)
      (by simp only [Nat.add_eq, Nat.mul_eq]; omega)
    simp only [hnd, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h'
    have hP' := hP.step hwf hc
    have hsq : sq + z * ((τ r).natAbs * (τ r).natAbs) ≤ Q := by omega
    have hok := okP_of_PInv (Q + 1) hP' hwf.tail
    simp only at hok
    rw [show Q - (sq + z * ((τ r).natAbs * (τ r).natAbs)) =
      wsumN (fun r => (τ r).natAbs * (τ r).natAbs) (cls.map Prod.fst) by omega] at h'
    simp only [Nat.ble_eq_true_of_le hsq, hok, Bool.not_true, Bool.false_or] at h'
    have ih := go_sound τ lens cls _ _ _ h' hwf.tail hP'
      (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) (by omega)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons]
      using ih

/-! ### The search on numbers -/

/-- The multiplicities of the class with root `r` in the cosets `k < vq` of `qn`. -/
def cellCounts (v : ℕ) (lab qn : ℕ → ℕ) (vq r : ℕ) : List ℕ :=
  let ys := ((List.range v).filter fun y => lab y == r).map qn
  (List.range vq).map fun k => ys.count k

theorem countTo_eq_countP (p : ℕ → Bool) : ∀ n, countTo p n = (List.range n).countP p
  | 0 => rfl
  | n + 1 => by
    rw [countTo, List.range_succ, List.countP_append, countTo_eq_countP p n]
    simp [List.countP_cons]

theorem getD_cellCounts (v : ℕ) (lab qn : ℕ → ℕ) {vq k : ℕ} (r : ℕ) (hk : k < vq) :
    (cellCounts v lab qn vq r).getD k 0 = countTo (fun y => lab y == r && qn y == k) v := by
  simp only [cellCounts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some, List.count, List.countP_map, List.countP_filter,
    countTo_eq_countP]
  congr 1
  funext y
  simp only [Function.comp_apply, Bool.and_comm]

/-- `t`'s classes, largest first, with their multiplicities in each partition `(qn, vq)`. -/
def liftCls (v : ℕ) (add : ℕ → ℕ → ℕ) (t : ℕ) (parts : List ((ℕ → ℕ) × ℕ)) :
    List ((ℕ × ℕ) × List (List ℕ)) :=
  (sortedCls v add t).map fun c =>
    (c, parts.map fun p => cellCounts v (cycLab v add t) p.1 p.2 c.1)

/-- Partition `i`'s cells at the start: the target `Y` (offset by `OFF`) and the coset's size. -/
def initCells (cls : List ((ℕ × ℕ) × List (List ℕ))) (i vq : ℕ) (Y : List ℤ) (OFF : ℕ) :
    List (ℕ × ℕ) :=
  (List.range vq).map fun k =>
    ((Y.getD k 0 + OFF).toNat, ((partCls i cls).map fun c => c.2.getD k 0).sum)

/-- Every partition's cells at the start. -/
def initP (cls : List ((ℕ × ℕ) × List (List ℕ))) (lens : List ℕ) (Ys : List (List ℤ))
    (OFF : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range lens.length).map fun i => initCells cls i (lens.getD i 0) (Ys.getD i []) OFF

/-- Every coset has at most `B` points. -/
def boundB (cls : List ((ℕ × ℕ) × List (List ℕ))) (lens : List ℕ) (B : ℕ) : Bool :=
  (List.range lens.length).all fun i => (List.range (lens.getD i 0)).all fun k =>
    Nat.ble ((partCls i cls).map fun c => c.2.getD k 0).sum B

/-- `WF`, checked. -/
def wfB (cls : List ((ℕ × ℕ) × List (List ℕ))) (lens : List ℕ) : Bool :=
  cls.all fun c => c.2.length == lens.length &&
    (List.range lens.length).all fun i =>
      (c.2.getD i []).length == lens.getD i 0 && (c.2.getD i []).sum == c.1.2

theorem wf_of_wfB {cls : List ((ℕ × ℕ) × List (List ℕ))} {lens : List ℕ}
    (h : wfB cls lens = true) : WF cls lens := by
  intro c hc
  simp only [wfB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h c hc
  exact ⟨h1, fun i hi => h2 i hi⟩

/-- The lifted search on the numbers `0, …, v − 1`: every `f` constant on the cycles of `t`, with
`|f| ≤ C`, `Σ f² = Q`, correlation `T` at every shift and coset sums `Ys` along the partitions
`parts` lies in `L` (`liftListCheck_sound`). -/
def liftListCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (t C Q : ℕ) (T : ℤ) (parts : List ((ℕ → ℕ) × ℕ))
    (Ys : List (List ℤ)) (L : List (List ℕ)) : Bool :=
  let cls := liftCls v add t parts
  cycLabelsOK v add t && wfB cls (parts.map Prod.snd) && boundB cls (parts.map Prod.snd) v &&
    go (shiftWs v add t) C Q T L (C * v) cls [] 0 (initP cls (parts.map Prod.snd) Ys (C * v))

theorem wsumN_one_cellCls (k : ℕ) : ∀ rest : List (ℕ × List ℕ),
    wsumN (fun _ => 1) (cellCls k rest) = (rest.map fun c => c.2.getD k 0).sum
  | [] => rfl
  | c :: rest => by
    have ih := wsumN_one_cellCls k rest
    simp only [cellCls, List.map_cons, wsumN, mul_one, List.sum_cons] at ih ⊢
    rw [ih]

theorem getD_initCells (cls : List ((ℕ × ℕ) × List (List ℕ))) (i vq : ℕ) (Y : List ℤ)
    (OFF : ℕ) {k : ℕ} (hk : k < vq) : (initCells cls i vq Y OFF).getD k (0, 0) =
      ((Y.getD k 0 + OFF).toNat, ((partCls i cls).map fun c => c.2.getD k 0).sum) := by
  simp [initCells, List.getD_eq_getElem?_getD, hk]

/-- A filtered sum over the numbers, regrouped by checked labels: each root counts its class's
members that pass. -/
theorem sum_filter_eq_roots {v : ℕ} {lab dist : ℕ → ℕ} {f : ℕ → ℤ}
    (hlab : ∀ y < v, lab y < v ∧ dist (lab y) = 0 ∧ f y = f (lab y)) (P : ℕ → Bool) :
    ∑ y ∈ (Finset.range v).filter (fun y => P y = true), f y =
      ((roots v dist).map fun r => (countTo (fun y => lab y == r && P y) v : ℤ) * f r).sum := by
  have hroot : ∀ y ∈ (Finset.range v).filter (fun y => P y = true),
      lab y ∈ (roots v dist).toFinset := fun y hy => by
    have h := hlab y (Finset.mem_range.1 (Finset.mem_filter.1 hy).1)
    simp only [List.mem_toFinset, roots, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨h.1, h.2.1⟩
  have hnodup : (roots v dist).Nodup := List.nodup_range.filter _
  calc ∑ y ∈ (Finset.range v).filter (fun y => P y = true), f y
      = ∑ y ∈ (Finset.range v).filter (fun y => P y = true), f (lab y) :=
        Finset.sum_congr rfl fun y hy => by
          rw [(hlab y (Finset.mem_range.1 (Finset.mem_filter.1 hy).1)).2.2]
    _ = ∑ r ∈ (roots v dist).toFinset,
          ∑ y ∈ (Finset.range v).filter (fun y => P y = true) with lab y = r, f r :=
        (Finset.sum_fiberwise_of_maps_to' hroot (fun r => f r)).symm
    _ = ∑ r ∈ (roots v dist).toFinset, (countTo (fun y => lab y == r && P y) v : ℤ) * f r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, countTo_eq, Finset.filter_filter]
        congr 3
        ext y
        simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, beq_iff_eq]
        tauto
    _ = _ := by rw [List.sum_toFinset _ hnodup]

/-- `liftListCheck` lists every `f` it rules in: its shifted values on the classes lie in `L`. -/
theorem liftListCheck_sound {v : ℕ} {add : ℕ → ℕ → ℕ} {t C Q : ℕ} {T : ℤ}
    {parts : List ((ℕ → ℕ) × ℕ)} {Ys : List (List ℤ)} {L : List (List ℕ)}
    (h : liftListCheck v add t C Q T parts Ys L = true) (f : ℕ → ℤ)
    (hb : ∀ y < v, |f y| ≤ C) (hinv : ∀ y < v, f (mulIdx add y t t) = f y)
    (hq : ∑ y ∈ Finset.range v, f y * f y = Q)
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g, 0 < g → g < v → ∑ y ∈ Finset.range v, f y * f (add y g) = T)
    (hY : ∀ i < parts.length, ∀ k < (parts.getD i (id, 0)).2,
      (Ys.getD i []).getD k 0 =
        ∑ y ∈ (Finset.range v).filter (fun y => (parts.getD i (id, 0)).1 y == k), f y) :
    (sortedCls v add t).map (fun cz => shiftVal C (f cz.1)) ∈ L := by
  simp only [liftListCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl, hwf⟩, hbd⟩, hv⟩ := h
  simp only [boundB, List.all_eq_true, List.mem_range, Nat.ble_eq] at hbd
  have hwf := wf_of_wfB hwf
  have hlab := labelsOK_spec (f := f) hl hinv
  have hperm : (sortedCls v add t).Perm (classes v (cycLab v add t) (cycDist v add t)) :=
    perm_sortBySize _
  have hw (F : ℤ → ℤ) :
      wsum (fun r => F (f r)) (sortedCls v add t) = ∑ y ∈ Finset.range v, F (f y) := by
    rw [wsum_perm _ hperm, sum_range_eq_wsum hlab F]
  have hkeys : (classes v (cycLab v add t) (cycDist v add t)).map Prod.fst =
      roots v (cycDist v add t) := by
    simp [classes, List.map_map, Function.comp_def]
  have hrs : ((sortedCls v add t).map Prod.fst).Perm (roots v (cycDist v add t)) := by
    rw [← hkeys]
    exact hperm.map Prod.fst
  have hnodup : ((sortedCls v add t).map Prod.fst).Nodup :=
    hrs.nodup_iff.2 (List.nodup_range.filter _)
  have hroot : ∀ y < v, cycLab v add t y ∈ (sortedCls v add t).map Prod.fst := fun y hy =>
    hrs.mem_iff.2 (by
      simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩)
  have hlt : ∀ cz ∈ sortedCls v add t, cz.1 < v := fun cz hcz => by
    have h := hrs.mem_iff.1 (List.mem_map_of_mem (f := Prod.fst) hcz)
    simp only [roots, List.mem_filter, List.mem_range] at h
    exact h.1
  have hb' : ∀ cz ∈ sortedCls v add t, |f cz.1| ≤ C := fun cz hcz => hb _ (hlt cz hcz)
  have hfst : (liftCls v add t parts).map Prod.fst = sortedCls v add t := by
    simp [liftCls, List.map_map, Function.comp_def]
  have hsq : wsumN (fun r => (f r).natAbs * (f r).natAbs)
      ((liftCls v add t parts).map Prod.fst) = Q := by
    rw [hfst]
    have e : (wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) : ℤ) = Q := by
      rw [natCast_wsumN_sq, ← hq]
      exact hw fun x => x * x
    exact_mod_cast e
  -- the cells at the start
  have hbcls : ∀ c ∈ liftCls v add t parts, |f c.1.1| ≤ C := fun c hc => by
    simp only [liftCls, List.mem_map] at hc
    obtain ⟨cz, hcz, rfl⟩ := hc
    exact hb' cz hcz
  have hP : PInv f C v (liftCls v add t parts) (parts.map Prod.snd)
      (initP (liftCls v add t parts) (parts.map Prod.snd) Ys (C * v)) := by
    refine ⟨by simp [initP], fun i hi => ?_⟩
    have hi' := hi
    rw [List.length_map] at hi
    have hgi : (parts.map Prod.snd).getD i 0 = (parts.getD i (id, 0)).2 := by
      simp [List.getD_eq_getElem?_getD, hi]
    have e : (initP (liftCls v add t parts) (parts.map Prod.snd) Ys (C * v)).getD i [] =
        initCells (liftCls v add t parts) i (parts.getD i (id, 0)).2 (Ys.getD i []) (C * v) := by
      simp [initP, List.getD_eq_getElem?_getD, hi]
    rw [e, hgi]
    refine ⟨by simp [initCells], fun k hk => ?_⟩
    have hUv := hbd i hi' k (by rwa [hgi])
    rw [getD_initCells _ _ _ _ _ hk]
    have hY' : (Ys.getD i []).getD k 0 =
        wsum f (cellCls k (partCls i (liftCls v add t parts))) := by
      rw [hY i hi k hk, sum_filter_eq_roots hlab]
      -- the coset sum, regrouped by classes in `sortedCls`'s order
      have hc : ∀ r, ((parts.map fun p => cellCounts v (cycLab v add t) p.1 p.2 r).getD i
          []).getD k 0 = countTo (fun y => cycLab v add t y == r &&
            ((parts.getD i (id, 0)).1 y == k)) v := by
        intro r
        have hk' : k < parts[i].2 := by simpa [List.getD_eq_getElem?_getD, hi] using hk
        have e : (parts.map fun p => cellCounts v (cycLab v add t) p.1 p.2 r).getD i [] =
            cellCounts v (cycLab v add t) parts[i].1 parts[i].2 r := by
          simp [List.getD_eq_getElem?_getD, hi]
        rw [e, getD_cellCounts _ _ _ _ hk']
        simp [List.getD_eq_getElem?_getD, hi]
      simp only [cellCls, partCls, liftCls, List.map_map, Function.comp_def, hc]
      rw [wsum_eq_map, List.map_map]
      have := (hperm.map fun cz => ((countTo (fun y => cycLab v add t y == cz.1 &&
        ((parts.getD i (id, 0)).1 y == k)) v : ℕ) : ℤ) * f cz.1).sum_eq
      simp only [Function.comp_def]
      rw [this, ← hkeys, List.map_map]
      rfl
    have hW1 := wsumN_one_cellCls k (partCls i (liftCls v add t parts))
    have hab := abs_wsum_le f (cellCls k (partCls i (liftCls v add t parts))) (fun cz hcz => by
      simp only [cellCls, partCls, List.map_map, List.mem_map, Function.comp_def] at hcz
      obtain ⟨c, hc, rfl⟩ := hcz
      exact hbcls c hc)
    have hUv' : wsumN (fun _ => 1) (cellCls k (partCls i (liftCls v add t parts))) ≤ v := by
      rw [hW1]; exact hUv
    have hCv : (C : ℤ) * wsumN (fun _ => 1) (cellCls k (partCls i (liftCls v add t parts))) ≤
        C * v := mul_le_mul_of_nonneg_left (by exact_mod_cast hUv') (Int.natCast_nonneg C)
    have hnn : 0 ≤ wsum f (cellCls k (partCls i (liftCls v add t parts))) + ((C * v : ℕ) : ℤ) := by
      have := neg_abs_le (wsum f (cellCls k (partCls i (liftCls v add t parts))))
      push_cast
      linarith
    refine ⟨?_, hW1.symm, hUv'⟩
    rw [hY', Int.toNat_of_nonneg hnn]
    push_cast
    ring
  have hk := go_sound (B := v) f (parts.map Prod.snd) _ [] 0 _ hv hwf hP hbcls
    (by rw [zero_add, hsq])
  simp only [List.reverse_nil, List.nil_append] at hk
  have hmap : (liftCls v add t parts).map (fun c => shiftVal C (f c.1.1)) =
      (sortedCls v add t).map (fun cz => shiftVal C (f cz.1)) := by
    simp [liftCls, List.map_map, Function.comp_def]
  rw [hmap] at hk
  refine hk.resolve_left fun hk => ?_
  have hsl : unshift C ((sortedCls v add t).map fun cz => shiftVal C (f cz.1)) =
      ((sortedCls v add t).map Prod.fst).map f := by
    simp only [unshift, List.map_map]
    refine List.map_congr_left fun cz hcz => ?_
    simp only [Function.comp_apply]
    rw [natCast_shiftVal (hb' cz hcz)]
    ring
  rw [hsl] at hk
  simp only [leafKilled, shiftWs, List.any_eq_true, List.mem_map, bne_iff_ne, ne_eq] at hk
  obtain ⟨_, ⟨g, hgm, rfl⟩, hne⟩ := hk
  have hgv : g < v ∧ g ≠ 0 := by
    simp only [roots, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hgm
    exact ⟨hgm.1.1, hgm.2⟩
  apply hne
  rw [corrW_weights hnodup hroot (fun y hy => hroot _ (hadd y g hy hgv.1)) f,
    ← hcorr g (Nat.pos_of_ne_zero hgv.2) hgv.1]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_range] at hy
  rw [← (hlab y hy).2.2, ← (hlab _ (hadd y g hy hgv.1)).2.2]

/-! ### The quotient lists (`halfListCheck` of `HalvedJoin`, here so this file stands alone) -/

/-- The coset search whose survivors meeting `VecDemands`-style demands must lie in `L`. -/
def quotListCheck (v : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ) (Q T K : ℤ) (t : ℕ) (s : ℤ)
    (L : List (List ℕ)) : Bool :=
  cycLabelsOK v add t &&
    valSearchL (shiftWs v add t) c Q.toNat K.toNat (s + c * v).toNat T L
      (sortedCls v add t) (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 K.toNat

/-- `quotListCheck` lists every `f` fixed by `t` with `|f| ≤ c`, `Σ f = s`, `Σ f² = Q`,
`Σ |f| ≤ K`, `K − Σ |f|` even and correlation `T` at every shift. -/
theorem quotListCheck_sound {v : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ}
    {L : List (List ℕ)} (h : quotListCheck v add c Q T K t s L = true) (f : ℕ → ℤ)
    (hb : ∀ y < v, |f y| ≤ c) (hinv : ∀ y < v, f (mulIdx add y t t) = f y)
    (hs : ∑ y ∈ Finset.range v, f y = s) (hq : ∑ y ∈ Finset.range v, f y * f y = Q)
    (ha : ∑ y ∈ Finset.range v, |f y| ≤ K)
    (hp : (K - ∑ y ∈ Finset.range v, |f y|) % 2 = 0)
    (hadd : ∀ y g, y < v → g < v → add y g < v)
    (hcorr : ∀ g, 0 < g → g < v → ∑ y ∈ Finset.range v, f y * f (add y g) = T) :
    (sortedCls v add t).map (fun cz => shiftVal c (f cz.1)) ∈ L := by
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun y _ => abs_nonneg (f y)) ha
  obtain ⟨K', rfl⟩ := Int.eq_ofNat_of_zero_le hK0
  have hQ0 : 0 ≤ Q := hq ▸ Finset.sum_nonneg fun y _ => mul_self_nonneg (f y)
  obtain ⟨Q', rfl⟩ := Int.eq_ofNat_of_zero_le hQ0
  simp only [quotListCheck, Int.toNat_natCast, Bool.and_eq_true] at h
  obtain ⟨hl, hv⟩ := h
  have hlab := labelsOK_spec (f := f) hl hinv
  have hperm : (sortedCls v add t).Perm (classes v (cycLab v add t) (cycDist v add t)) :=
    perm_sortBySize _
  have hw (F : ℤ → ℤ) :
      wsum (fun r => F (f r)) (sortedCls v add t) = ∑ y ∈ Finset.range v, F (f y) := by
    rw [wsum_perm _ hperm, sum_range_eq_wsum hlab F]
  have hkeys : (classes v (cycLab v add t) (cycDist v add t)).map Prod.fst =
      roots v (cycDist v add t) := by
    simp [classes, List.map_map, Function.comp_def]
  have hrs : ((sortedCls v add t).map Prod.fst).Perm (roots v (cycDist v add t)) := by
    rw [← hkeys]
    exact hperm.map Prod.fst
  have hnodup : ((sortedCls v add t).map Prod.fst).Nodup :=
    hrs.nodup_iff.2 (List.nodup_range.filter _)
  have hroot : ∀ y < v, cycLab v add t y ∈ (sortedCls v add t).map Prod.fst := fun y hy =>
    hrs.mem_iff.2 (by
      simp only [roots, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨(hlab y hy).1, (hlab y hy).2.1⟩)
  have hlt : ∀ cz ∈ sortedCls v add t, cz.1 < v := fun cz hcz => by
    have h := hrs.mem_iff.1 (List.mem_map_of_mem (f := Prod.fst) hcz)
    simp only [roots, List.mem_filter, List.mem_range] at h
    exact h.1
  have hb' : ∀ cz ∈ sortedCls v add t, |f cz.1| ≤ c := fun cz hcz => hb _ (hlt cz hcz)
  have hv1 : wsum (fun _ => 1) (sortedCls v add t) = v := by
    rw [hw fun _ => 1]
    simp
  have hsu : wsumN (fun r => shiftVal c (f r)) (sortedCls v add t) = (s + c * v).toNat := by
    have e : (wsumN (fun r => shiftVal c (f r)) (sortedCls v add t) : ℤ) = s + c * v := by
      rw [natCast_wsumN_shift f _ hb', hv1, ← hs]
      exact congrArg (· + (c : ℤ) * v) (hw fun x => x)
    rw [← e, Int.toNat_natCast]
  have hsq : wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) = Q' := by
    have e : (wsumN (fun r => (f r).natAbs * (f r).natAbs) (sortedCls v add t) : ℤ) = Q' := by
      rw [natCast_wsumN_sq, ← hq]
      exact hw fun x => x * x
    exact_mod_cast e
  have hab : (wsumN (fun r => (f r).natAbs) (sortedCls v add t) : ℤ) =
      ∑ y ∈ Finset.range v, |f y| := by
    rw [natCast_wsumN_abs]
    exact hw fun x => |x|
  rw [← hab] at ha hp
  have ha' : wsumN (fun r => (f r).natAbs) (sortedCls v add t) ≤ K' := by exact_mod_cast ha
  have hk := valSearchL_sound f _ _ [] 0 0 0 K' hv rfl hb' (by rw [zero_add, hsu])
    (by rw [zero_add, hsq]) (by rw [zero_add]; exact ha') (by rw [zero_add]; omega)
    (Nat.le_add_right _ _)
  simp only [List.reverse_nil, List.nil_append] at hk
  refine hk.resolve_left fun hk => ?_
  have hsl : unshift c ((sortedCls v add t).map fun cz => shiftVal c (f cz.1)) =
      ((sortedCls v add t).map Prod.fst).map f := by
    simp only [unshift, List.map_map]
    refine List.map_congr_left fun cz hcz => ?_
    simp only [Function.comp_apply]
    rw [natCast_shiftVal (hb' cz hcz)]
    ring
  rw [hsl] at hk
  simp only [leafKilled, shiftWs, List.any_eq_true, List.mem_map, bne_iff_ne, ne_eq] at hk
  obtain ⟨_, ⟨g, hgm, rfl⟩, hne⟩ := hk
  have hgv : g < v ∧ g ≠ 0 := by
    simp only [roots, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hgm
    exact ⟨hgm.1.1, hgm.2⟩
  apply hne
  rw [corrW_weights hnodup hroot (fun y hy => hroot _ (hadd y g hy hgv.1)) f,
    ← hcorr g (Nat.pos_of_ne_zero hgv.2) hgv.1]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_range] at hy
  rw [← (hlab y hy).2.2, ← (hlab _ (hadd y g hy hgv.1)).2.2]

/-- `quotListCheck`'s nodes `d` levels down. -/
def quotNodes (v : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ) (Q K : ℤ) (t : ℕ) (s : ℤ) (d : ℕ) :
    List Node :=
  frontier c Q.toNat (s + c * v).toNat d (sortedCls v add t)
    (wsumN (fun _ => 1) (sortedCls v add t)) [] 0 0 0 K.toNat

/-- `quotListCheck`'s search from a node. -/
def quotRun (v : ℕ) (add : ℕ → ℕ → ℕ) (c : ℕ) (Q T K : ℤ) (t : ℕ) (s : ℤ)
    (L : List (List ℕ)) (n : Node) : Bool :=
  n.runL (shiftWs v add t) c Q.toNat K.toNat (s + c * v).toNat T L

theorem quotListCheck_of_nodes {v : ℕ} {add : ℕ → ℕ → ℕ} {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ}
    {L : List (List ℕ)} {d : ℕ} (hl : cycLabelsOK v add t = true)
    (h : ∀ n ∈ quotNodes v add c Q K t s d, quotRun v add c Q T K t s L n = true) :
    quotListCheck v add c Q T K t s L = true := by
  rw [quotListCheck, hl, Bool.true_and]
  exact valSearchL_of_frontier d _ _ _ _ _ _ _ h

/-- The split quotient search's top: labels checked, at most `N` nodes `d` levels down. -/
def quotTop (ds : List ℕ) (c : ℕ) (Q K : ℤ) (t : ℕ) (s : ℤ) (d N : ℕ) : Bool :=
  onGrp ds fun v add =>
    cycLabelsOK v add t && decide ((quotNodes v add c Q K t s d).length ≤ N)

/-- The nodes `a, …, b − 1` of the split quotient search pass. -/
def quotSlice (ds : List ℕ) (c : ℕ) (Q T K : ℤ) (t : ℕ) (s : ℤ) (L : List (List ℕ))
    (d a b : ℕ) : Bool :=
  onGrp ds fun v add =>
    sliceOK (quotNodes v add c Q K t s d) (quotRun v add c Q T K t s L) a b

/-- The quotient search from `quotTop` and slices `[0, c₁), [c₁, c₂), …` of the nodes `d` levels
down. -/
theorem quotList_of_slices {ds : List ℕ} {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ}
    {L : List (List ℕ)} {d : ℕ} (cuts : List ℕ)
    (htop : quotTop ds c Q K t s d (lastCut 0 cuts) = true)
    (hsl : SlicesPass (quotSlice ds c Q T K t s L d) (0 :: cuts)) :
    onGrp ds (fun v add => quotListCheck v add c Q T K t s L) = true := by
  obtain ⟨hds, htop⟩ := onGrp_spec htop
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htop
  have e : quotSlice ds c Q T K t s L d = fun a b =>
      sliceOK (quotNodes (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
        (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) c Q K t s d)
        (quotRun (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
          (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) c Q T K t s L) a b := by
    funext a b
    simp only [quotSlice, onGrp, dite_eq_left hds]
  rw [e] at hsl
  simp only [onGrp, dite_eq_left hds]
  exact quotListCheck_of_nodes htop.1 fun n hn =>
    all_of_slices cuts 0 hsl htop.2 n (by rwa [List.drop_zero])

/-! ### On groups -/

section Group

variable {H : Type*} [AddCommGroup H] [Fintype H] [Indexed H]

/-- Every `a : H → ℤ` fixed by `x ↦ t x` with `VecDemands c Q T K` and `Σ a = s` is in the list
`quotListCheck` was given. -/
theorem mem_of_quotListCheck {c : ℕ} {Q T K : ℤ} {t : ℕ} {s : ℤ} {L : List (List ℕ)}
    (h : quotListCheck (Indexed.size H) (Indexed.addIdx H) c Q T K t s L = true) {a : H → ℤ}
    (hd : VecDemands c Q T K a) (ht : ∀ x, a (t • x) = a x) (hs : ∑ x, a x = s) :
    (sortedCls (Indexed.size H) (Indexed.addIdx H) t).map
      (fun cz => shiftVal c (natFun a cz.1)) ∈ L := by
  classical
  have hsum (F : ℤ → ℤ) : ∑ y ∈ Finset.range (Indexed.size H), F (natFun a y) = ∑ x, F (a x) := by
    rw [← sum_equiv (G := H) fun y => F (natFun a y)]
    simp only [natFun_equiv]
  obtain ⟨hinv, hb⟩ := natFun_facts ht hd.bound
  refine quotListCheck_sound h (natFun a) hb hinv ?_ ?_ ?_ ?_ (fun y g hy hg => ?_)
    (fun g hg0 hg => ?_)
  · rw [← hs]
    exact hsum fun x => x
  · rw [hsum fun x => x * x]
    exact hd.sq
  · rw [hsum fun x => |x|]
    exact hd.abs
  · rw [hsum fun x => |x|]
    exact hd.parity
  · exact addIdx_lt hy hg
  · obtain ⟨gH, rfl⟩ := exists_equiv_eq hg
    have hne : gH ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      omega
    rw [← hd.corr gH hne,
      ← sum_equiv (G := H) fun y => natFun a y * natFun a (Indexed.addIdx H y (Indexed.equiv gH))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, natFun_equiv, natFun_equiv]

end Group

section Push

variable {H H' : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup H'] [Fintype H']
  [DecidableEq H']

open ChannelMultiplier in
/-- The coset sums of a vector meeting `VecDemands C Q T K` along `φ` with fibres of size `c`
meet `VecDemands (C c) (Q + T (c − 1)) (T c) K`, with the same sum. -/
theorem fibreSum_demands {C c : ℕ} {Q T K : ℤ} {a : H → ℤ} (hd : VecDemands C Q T K a)
    (φ : H →+ H') (hφ : Function.Surjective φ) (hc : Fintype.card H = c * Fintype.card H') :
    VecDemands (C * c) (Q + T * ((c : ℤ) - 1)) (T * c) K (fibreSum φ a) := by
  classical
  have hfib := card_fibre_eq hφ hc
  have habs : ∀ h, |fibreSum φ a h| ≤ ∑ x ∈ fibre φ h, |a x| := fun h =>
    Finset.abs_sum_le_sum_abs _ _
  have hsumabs : ∑ h, |fibreSum φ a h| ≤ ∑ x, |a x| :=
    (Finset.sum_le_sum fun h _ => habs h).trans (le_of_eq (sum_fibre φ _))
  have hsum : ∑ h, fibreSum φ a h = ∑ x, a x := sum_fibre φ a
  have hpar (b : ℤ) : (2 : ℤ) ∣ |b| - b := by
    rcases abs_choice b with h | h <;> rw [h]
    · simp
    · exact ⟨-b, by ring⟩
  have hdA : (2 : ℤ) ∣ ∑ h, |fibreSum φ a h| - ∑ h, fibreSum φ a h := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun h _ => hpar _
  have hda : (2 : ℤ) ∣ ∑ x, |a x| - ∑ x, a x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun x _ => hpar _
  have hk := hd.parity
  have hg0 : ∀ g' : H', ∑ g ∈ fibre φ g', ∑ x, a x * a (x + g) =
      (if g' = 0 then Q - T else 0) + T * c := by
    intro g'
    have e : ∀ g ∈ fibre φ g', ∑ x, a x * a (x + g) = (if g = 0 then Q - T else 0) + T := by
      intro g _
      by_cases hg : g = 0
      · subst hg
        simp only [add_zero, ↓reduceIte, hd.sq]
        ring
      · simp only [hg, ↓reduceIte, zero_add]
        exact hd.corr g hg
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, hfib, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    by_cases hg' : g' = 0
    · subst hg'
      have : (fibre φ 0).filter (fun g => g = 0) = {0} := by
        ext g
        simp only [Finset.mem_filter, fibre, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨map_zero φ, rfl⟩
      simp only [this, Finset.card_singleton, ↓reduceIte]
      ring
    · have : (fibre φ g').filter (fun g => g = 0) = ∅ := by
        ext g
        simp only [Finset.mem_filter, fibre, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        rintro h rfl
        exact hg' (by rw [← h, map_zero])
      simp only [this, Finset.card_empty, hg', ↓reduceIte]
      ring
  refine ⟨fun h => ?_, ?_, fun g hg => ?_, ?_, ?_⟩
  · refine (habs h).trans ?_
    calc ∑ x ∈ fibre φ h, |a x| ≤ ∑ _x ∈ fibre φ h, (C : ℤ) :=
          Finset.sum_le_sum fun x _ => hd.bound x
      _ = C * c := by rw [Finset.sum_const, hfib, nsmul_eq_mul]; ring
  · have := fibreSum_autocorr_eq φ a 0
    simp only [add_zero] at this
    rw [this, hg0]
    simp only [↓reduceIte]
    ring
  · rw [fibreSum_autocorr_eq, hg0]
    simp only [hg, ↓reduceIte, zero_add]
  · exact hsumabs.trans hd.abs
  · obtain ⟨u, hu⟩ := hdA
    obtain ⟨w, hw⟩ := hda
    rw [hsum] at hu
    omega

open ChannelMultiplier in
/-- The coset sums of a `t`-fixed vector are `t`-fixed, for `t` prime to `|H|`. -/
theorem fibreSum_fixed {a : H → ℤ} {t : ℕ} (ht : ∀ x, a (t • x) = a x) (φ : H →+ H')
    {c : ℕ} (hc : Fintype.card H = c * Fintype.card H') (htH : Nat.Coprime t (Fintype.card H))
    (h : H') : fibreSum φ a (t • h) = fibreSum φ a h := by
  classical
  have htH' : Nat.Coprime t (Fintype.card H') := htH.coprime_dvd_right ⟨c, by rw [hc]; ring⟩
  have hinj : Function.Injective fun x : H => t • x := by
    simpa only [natCast_zsmul] using
      zsmul_injective_of_isCoprime (G := H) (z := t) (Nat.isCoprime_iff_coprime.2 htH)
  have hinj' : Function.Injective fun x : H' => t • x := by
    simpa only [natCast_zsmul] using
      zsmul_injective_of_isCoprime (G := H') (z := t) (Nat.isCoprime_iff_coprime.2 htH')
  let σ : H ≃ H := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  simp only [fibreSum, fibre, Finset.sum_filter]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [σ, Equiv.ofBijective_apply, map_nsmul, ht]
  by_cases hx : φ x = h
  · simp [hx]
  · have : ¬ t • φ x = t • h := fun e => hx (hinj' e)
    simp [hx, this]

end Push

/-- Every pair of target vectors, one from each partition's list, passes `liftListCheck`. -/
def liftAll (v : ℕ) (add : ℕ → ℕ → ℕ) (t C Q : ℕ) (T : ℤ) (q₁ q₂ : (ℕ → ℕ) × ℕ)
    (V₁ V₂ : List (List ℤ)) (L : List (List ℕ)) : Bool :=
  V₁.all fun Y₁ => V₂.all fun Y₂ => liftListCheck v add t C Q T [q₁, q₂] [Y₁, Y₂] L

/-! ### Splitting the lifted search over several declarations -/

/-- A node of `go`: its arguments after `Ws C Q T L OFF`. -/
structure LNode where
  /-- The classes left. -/
  cls : List ((ℕ × ℕ) × List (List ℕ))
  /-- The shifted values chosen, reversed. -/
  pre : List ℕ
  /-- Weighted `Σ x²`. -/
  sq : ℕ
  /-- The cells. -/
  P : List (List (ℕ × ℕ))

/-- `go` from a node. -/
def LNode.run (Ws : List (List (List ℕ))) (C Q : ℕ) (T : ℤ) (L : List (List ℕ)) (OFF : ℕ)
    (n : LNode) : Bool :=
  go Ws C Q T L OFF n.cls n.pre n.sq n.P

/-- The nodes `d` levels below `go`'s node that it does not cut, in the order it visits them. -/
def lFrontier (C Q OFF : ℕ) :
    ℕ → List ((ℕ × ℕ) × List (List ℕ)) → List ℕ → ℕ → List (List (ℕ × ℕ)) → List LNode
  | 0, cls, pre, sq, P => [⟨cls, pre, sq, P⟩]
  | _ + 1, [], pre, sq, P => [⟨[], pre, sq, P⟩]
  | d + 1, ((_, z), ms) :: cls, pre, sq, P =>
    flatNat (fun u =>
      let sq' := Nat.add sq (Nat.mul z (Nat.mul (ndist C u) (ndist C u)))
      let P' := stepP C u P ms
      if Nat.ble sq' Q && okP (Nat.add Q 1) OFF (Nat.sub Q sq') P' then
        lFrontier C Q OFF d cls (u :: pre) sq' P'
      else []) 0 (Nat.add (Nat.mul 2 C) 1)

/-- `go` holds at a node when it holds at every node of its frontier. -/
theorem go_of_frontier {Ws : List (List (List ℕ))} {C Q : ℕ} {T : ℤ} {L : List (List ℕ)}
    {OFF : ℕ} : ∀ (d : ℕ) (cls : List ((ℕ × ℕ) × List (List ℕ))) (pre : List ℕ) (sq : ℕ)
      (P : List (List (ℕ × ℕ))),
      (∀ n ∈ lFrontier C Q OFF d cls pre sq P, n.run Ws C Q T L OFF = true) →
      go Ws C Q T L OFF cls pre sq P = true
  | 0, _, _, _, _, h => h _ List.mem_cons_self
  | _ + 1, [], _, _, _, h => h _ List.mem_cons_self
  | d + 1, ((r, z), ms) :: cls, pre, sq, P, h => by
    simp only [go, allNat_iff]
    intro u h1 h2
    by_cases hk : (Nat.ble (Nat.add sq (Nat.mul z (Nat.mul (ndist C u) (ndist C u)))) Q &&
        okP (Nat.add Q 1) OFF (Nat.sub Q (Nat.add sq (Nat.mul z (Nat.mul (ndist C u)
          (ndist C u))))) (stepP C u P ms)) = true
    · simp only [Bool.and_eq_true] at hk
      simp only [hk.1, hk.2, Bool.not_true, Bool.false_or]
      refine go_of_frontier d cls _ _ _ fun n hn => h n ?_
      simp only [lFrontier, mem_flatNat]
      refine ⟨u, h1, h2, ?_⟩
      simp only [hk.1, hk.2, Bool.and_self, ↓reduceIte]
      exact hn
    · simp only [Bool.and_eq_true, not_and_or, Bool.not_eq_true] at hk
      rcases hk with hk | hk <;> simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at hk ⊢ <;>
        simp [hk]

/-- The nodes `a, …, b − 1` of `N` pass `run`. -/
def lSliceOK (N : List LNode) (run : LNode → Bool) (a b : ℕ) : Bool :=
  ((N.drop a).take (b - a)).all run

/-- Slices from `a` up to a last cut past the end cover every node from `a` on. -/
theorem all_of_lSlices {N : List LNode} {run : LNode → Bool} :
    ∀ (cuts : List ℕ) (a : ℕ), SlicesPass (lSliceOK N run) (a :: cuts) →
      N.length ≤ lastCut a cuts → ∀ n ∈ N.drop a, run n = true
  | [], a, _, hl, n, hn => by
    simp only [lastCut] at hl
    rw [List.drop_eq_nil_of_le hl] at hn
    simp at hn
  | b :: cuts, a, h, hl, n, hn => by
    have h' : lSliceOK N run a b = true ∧ SlicesPass (lSliceOK N run) (b :: cuts) := h
    rw [← List.take_append_drop (b - a) (N.drop a), List.mem_append, List.drop_drop] at hn
    rcases hn with hn | hn
    · exact List.all_eq_true.1 h'.1 n hn
    · exact all_of_lSlices cuts b h'.2 hl n (List.drop_subset_drop_left N (by omega) hn)

/-- The start of the lifted search on `Grp ds` for one pair of targets. -/
def liftStart (v : ℕ) (add : ℕ → ℕ → ℕ) (t C : ℕ) (parts : List ((ℕ → ℕ) × ℕ))
    (Ys : List (List ℤ)) : List ((ℕ × ℕ) × List (List ℕ)) × List (List (ℕ × ℕ)) :=
  let cls := liftCls v add t parts
  (cls, initP cls (parts.map Prod.snd) Ys (C * v))

/-- The split lifted search's top: the checks of `liftListCheck` and at most `N` nodes `d` levels
down. -/
def liftTop (ds : List ℕ) (t C Q : ℕ) (q₁ q₂ : List ℕ) (Y₁ Y₂ : List ℤ) (d N : ℕ) : Bool :=
  onGrp ds fun v add =>
    let cls := liftCls v add t [(LiftSearch.qIdx ds q₁, q₁.prod), (LiftSearch.qIdx ds q₂, q₂.prod)]
    cycLabelsOK v add t && wfB cls [q₁.prod, q₂.prod] && boundB cls [q₁.prod, q₂.prod] v &&
      decide ((lFrontier C Q (C * v) d cls [] 0
        (initP cls [q₁.prod, q₂.prod] [Y₁, Y₂] (C * v))).length ≤ N)

/-- The nodes `a, …, b − 1` of the split lifted search pass. -/
def liftSlice (ds : List ℕ) (t C Q : ℕ) (T : ℤ) (q₁ q₂ : List ℕ) (Y₁ Y₂ : List ℤ)
    (L : List (List ℕ)) (d a b : ℕ) : Bool :=
  onGrp ds fun v add =>
    let cls := liftCls v add t [(LiftSearch.qIdx ds q₁, q₁.prod), (LiftSearch.qIdx ds q₂, q₂.prod)]
    lSliceOK (lFrontier C Q (C * v) d cls [] 0 (initP cls [q₁.prod, q₂.prod] [Y₁, Y₂] (C * v)))
      (LNode.run (shiftWs v add t) C Q T L (C * v)) a b

/-- The lifted search for one pair of targets from `liftTop` and slices `[0, c₁), [c₁, c₂), …` of
the nodes `d` levels down. -/
theorem liftCheck_of_slices {ds : List ℕ} {t C Q : ℕ} {T : ℤ} {q₁ q₂ : List ℕ}
    {Y₁ Y₂ : List ℤ} {L : List (List ℕ)} {d : ℕ} (cuts : List ℕ)
    (htop : liftTop ds t C Q q₁ q₂ Y₁ Y₂ d (lastCut 0 cuts) = true)
    (hsl : SlicesPass (liftSlice ds t C Q T q₁ q₂ Y₁ Y₂ L d) (0 :: cuts)) :
    onGrp ds (fun v add => liftListCheck v add t C Q T
      [(LiftSearch.qIdx ds q₁, q₁.prod), (LiftSearch.qIdx ds q₂, q₂.prod)] [Y₁, Y₂] L) = true := by
  obtain ⟨hds, htop⟩ := onGrp_spec htop
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htop
  obtain ⟨⟨⟨hl, hwf⟩, hbd⟩, hlen⟩ := htop
  have e : liftSlice ds t C Q T q₁ q₂ Y₁ Y₂ L d = fun a b =>
      lSliceOK (lFrontier C Q (C * @Indexed.size (Grp ds) _ (Grp.indexed ds hds)) d
        (liftCls (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
          (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) t
          [(LiftSearch.qIdx ds q₁, q₁.prod), (LiftSearch.qIdx ds q₂, q₂.prod)]) [] 0
        (initP (liftCls (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
          (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) t
          [(LiftSearch.qIdx ds q₁, q₁.prod), (LiftSearch.qIdx ds q₂, q₂.prod)])
          [q₁.prod, q₂.prod] [Y₁, Y₂] (C * @Indexed.size (Grp ds) _ (Grp.indexed ds hds))))
        (LNode.run (shiftWs (@Indexed.size (Grp ds) _ (Grp.indexed ds hds))
          (@Indexed.addIdx (Grp ds) _ (Grp.indexed ds hds)) t) C Q T L
          (C * @Indexed.size (Grp ds) _ (Grp.indexed ds hds))) a b := by
    funext a b
    simp only [liftSlice, onGrp, dite_eq_left hds]
  rw [e] at hsl
  simp only [onGrp, dite_eq_left hds, liftListCheck, List.map_cons, List.map_nil, hl, hwf, hbd,
    Bool.true_and]
  exact go_of_frontier d _ _ _ _ fun n hn =>
    all_of_lSlices cuts 0 hsl hlen n (by rwa [List.drop_zero])

/-- `liftAll` one first target at a time. -/
theorem onGrp_liftAll_cons {ds : List ℕ} {t C Q : ℕ} {T : ℤ} {q₁ q₂ : (ℕ → ℕ) × ℕ}
    {Y₁ : List ℤ} {V₁ V₂ : List (List ℤ)} {L : List (List ℕ)}
    (h₁ : onGrp ds (fun v add => liftAll v add t C Q T q₁ q₂ [Y₁] V₂ L) = true)
    (h₂ : onGrp ds (fun v add => liftAll v add t C Q T q₁ q₂ V₁ V₂ L) = true) :
    onGrp ds (fun v add => liftAll v add t C Q T q₁ q₂ (Y₁ :: V₁) V₂ L) = true := by
  obtain ⟨hds, h₁⟩ := onGrp_spec h₁
  obtain ⟨hds₂, h₂⟩ := onGrp_spec h₂
  simp only [onGrp, dite_eq_left hds]
  simp only [liftAll, List.all_cons, List.all_nil, Bool.and_true] at h₁ h₂ ⊢
  rw [h₁, h₂, Bool.and_self]

/-- `liftAll` for one first target, one second target at a time. -/
theorem onGrp_liftAll_cons₂ {ds : List ℕ} {t C Q : ℕ} {T : ℤ} {q₁ q₂ : (ℕ → ℕ) × ℕ}
    {Y₁ Y₂ : List ℤ} {V₂ : List (List ℤ)} {L : List (List ℕ)}
    (h₁ : onGrp ds (fun v add => liftListCheck v add t C Q T [q₁, q₂] [Y₁, Y₂] L) = true)
    (h₂ : onGrp ds (fun v add => liftAll v add t C Q T q₁ q₂ [Y₁] V₂ L) = true) :
    onGrp ds (fun v add => liftAll v add t C Q T q₁ q₂ [Y₁] (Y₂ :: V₂) L) = true := by
  obtain ⟨hds, h₁⟩ := onGrp_spec h₁
  obtain ⟨hds₂, h₂⟩ := onGrp_spec h₂
  simp only [onGrp, dite_eq_left hds]
  simp only [liftAll, List.all_cons, List.all_nil, Bool.and_true] at h₁ h₂ ⊢
  rw [h₁, h₂, Bool.and_self]

theorem onGrp_liftAll_nil {ds : List ℕ} {t C Q : ℕ} {T : ℤ} {q₁ q₂ : (ℕ → ℕ) × ℕ}
    {V₂ : List (List ℤ)} {L : List (List ℕ)} (hds : ∀ d ∈ ds, 0 < d) :
    onGrp ds (fun v add => liftAll v add t C Q T q₁ q₂ [] V₂ L) = true := by
  simp only [onGrp, dite_eq_left hds, liftAll, List.all_nil]

theorem onGrp_liftAll_nil₂ {ds : List ℕ} {t C Q : ℕ} {T : ℤ} {q₁ q₂ : (ℕ → ℕ) × ℕ}
    {Y₁ : List ℤ} {L : List (List ℕ)} (hds : ∀ d ∈ ds, 0 < d) :
    onGrp ds (fun v add => liftAll v add t C Q T q₁ q₂ [Y₁] [] L) = true := by
  simp only [onGrp, dite_eq_left hds, liftAll, List.all_cons, List.all_nil, Bool.and_true]

section Lift

variable {H H₁ H₂ : Type*} [AddCommGroup H] [Fintype H] [Indexed H] [AddCommGroup H₁]
  [Fintype H₁] [Indexed H₁] [AddCommGroup H₂] [Fintype H₂] [Indexed H₂]

omit [Fintype H₁] in
open ChannelMultiplier in
/-- A coset-sum vector on a quotient, read on the numbers: its `k`-th entry is the sum of `a` over
the numbers that `qn` sends to `k`. -/
theorem natFun_fibreSum [DecidableEq H₁] {a : H → ℤ} (φ : H →+ H₁) (qn : ℕ → ℕ)
    (hq : ∀ x : H, qn (Indexed.equiv x) = Indexed.equiv (φ x)) {k : ℕ}
    (hk : k < Indexed.size H₁) :
    natFun (fibreSum φ a) k =
      ∑ y ∈ (Finset.range (Indexed.size H)).filter (fun y => qn y == k), natFun a y := by
  classical
  obtain ⟨h, rfl⟩ := exists_equiv_eq hk
  rw [natFun_equiv, Finset.sum_filter, ← sum_equiv (G := H)]
  simp only [natFun_equiv, hq, fibreSum, fibre, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : (Indexed.equiv (φ x) : ℕ) = Indexed.equiv h ↔ φ x = h := by
    rw [Fin.val_inj, Equiv.apply_eq_iff_eq]
  by_cases hx : φ x = h <;> simp [hx, this]

omit [Fintype H] in
/-- The vector of a list entry made from `f` is `f` on the numbers. -/
theorem vecOf_natFun {t c : ℕ} (hl : cycLabelsOK (Indexed.size H) (Indexed.addIdx H) t = true)
    {a : H → ℤ} (ht : ∀ x, a (t • x) = a x) (hb : ∀ x, |a x| ≤ c) :
    vecOf (Indexed.size H) (Indexed.addIdx H) t c
      ((sortedCls (Indexed.size H) (Indexed.addIdx H) t).map
        fun cz => shiftVal c (natFun a cz.1)) =
      (List.range (Indexed.size H)).map (natFun a) := by
  obtain ⟨hinv, hb'⟩ := natFun_facts ht hb
  simp only [vecOf]
  refine List.map_congr_left fun y hy => ?_
  exact entryVal_eq hl hinv hb' (List.mem_range.1 hy)

omit [Indexed H] in
open ChannelMultiplier in
/-- The coset sums along `φ` of a `t`-fixed `a` with `VecDemands C Q T K` and `Σ a = s` are, on
the numbers, a vector of the list `V` of `quotListCheck`'s entries. -/
theorem vec_mem_of_quotList [DecidableEq H₁] {C Q : ℕ} {T K : ℤ} {t : ℕ} {s : ℤ}
    {Lq : List (List ℕ)} {Vq : List (List ℤ)} (htH : Nat.Coprime t (Fintype.card H))
    (φ : H →+ H₁) (hφ : Function.Surjective φ) {c : ℕ}
    (hc : Fintype.card H = c * Fintype.card H₁)
    (hL : quotListCheck (Indexed.size H₁) (Indexed.addIdx H₁) (C * c)
      (Q + T * ((c : ℤ) - 1)) (T * c) K t s Lq = true)
    (hV : Lq.map (vecOf (Indexed.size H₁) (Indexed.addIdx H₁) t (C * c)) = Vq)
    {a : H → ℤ} (hd : VecDemands C Q T K a) (ht : ∀ x, a (t • x) = a x) (hs : ∑ x, a x = s) :
    (List.range (Indexed.size H₁)).map (natFun (fibreSum φ a)) ∈ Vq := by
  have hd' := fibreSum_demands hd φ hφ hc
  have ht' := fibreSum_fixed ht φ hc htH
  have hs' : ∑ h, fibreSum φ a h = s := by
    change ∑ h, ∑ x ∈ fibre φ h, a x = s
    rw [sum_fibre φ a, hs]
  have hm := mem_of_quotListCheck hL hd' ht' hs'
  rw [← hV]
  have hl : cycLabelsOK (Indexed.size H₁) (Indexed.addIdx H₁) t = true := by
    simp only [quotListCheck, Bool.and_eq_true] at hL
    exact hL.1
  rw [← vecOf_natFun hl ht' (fun h => by exact_mod_cast hd'.bound h)]
  exact List.mem_map_of_mem hm

open ChannelMultiplier in
/-- Every `t`-fixed `a` on `H` with `VecDemands C Q T K` and `Σ a = s` lies in `L` when its coset
sums along `φ₁`, `φ₂` lie in the lists `L₁`, `L₂` (vectors `V₁`, `V₂`) and `liftAll` passes. -/
theorem mem_of_lift {C Q : ℕ} {T K : ℤ} {t : ℕ} {s : ℤ} {L L₁ L₂ : List (List ℕ)}
    {V₁ V₂ : List (List ℤ)} (htH : Nat.Coprime t (Fintype.card H))
    (φ₁ : H →+ H₁) (hφ₁ : Function.Surjective φ₁) {c₁ : ℕ}
    (hc₁ : Fintype.card H = c₁ * Fintype.card H₁) (qn₁ : ℕ → ℕ)
    (hq₁ : ∀ x : H, qn₁ (Indexed.equiv x) = Indexed.equiv (φ₁ x))
    (φ₂ : H →+ H₂) (hφ₂ : Function.Surjective φ₂) {c₂ : ℕ}
    (hc₂ : Fintype.card H = c₂ * Fintype.card H₂) (qn₂ : ℕ → ℕ)
    (hq₂ : ∀ x : H, qn₂ (Indexed.equiv x) = Indexed.equiv (φ₂ x))
    (hL₁ : quotListCheck (Indexed.size H₁) (Indexed.addIdx H₁) (C * c₁)
      (Q + T * ((c₁ : ℤ) - 1)) (T * c₁) K t s L₁ = true)
    (hV₁ : L₁.map (vecOf (Indexed.size H₁) (Indexed.addIdx H₁) t (C * c₁)) = V₁)
    (hL₂ : quotListCheck (Indexed.size H₂) (Indexed.addIdx H₂) (C * c₂)
      (Q + T * ((c₂ : ℤ) - 1)) (T * c₂) K t s L₂ = true)
    (hV₂ : L₂.map (vecOf (Indexed.size H₂) (Indexed.addIdx H₂) t (C * c₂)) = V₂)
    (hall : liftAll (Indexed.size H) (Indexed.addIdx H) t C Q T (qn₁, Indexed.size H₁)
      (qn₂, Indexed.size H₂) V₁ V₂ L = true)
    {a : H → ℤ} (hd : VecDemands C Q T K a) (ht : ∀ x, a (t • x) = a x) (hs : ∑ x, a x = s) :
    (sortedCls (Indexed.size H) (Indexed.addIdx H) t).map
      (fun cz => shiftVal C (natFun a cz.1)) ∈ L := by
  classical
  have h₁ := vec_mem_of_quotList htH φ₁ hφ₁ hc₁ hL₁ hV₁ hd ht hs
  have h₂ := vec_mem_of_quotList htH φ₂ hφ₂ hc₂ hL₂ hV₂ hd ht hs
  simp only [liftAll, List.all_eq_true] at hall
  have hc := hall _ h₁ _ h₂
  obtain ⟨hinv, hb⟩ := natFun_facts ht hd.bound
  have hsum (F : ℤ → ℤ) : ∑ y ∈ Finset.range (Indexed.size H), F (natFun a y) = ∑ x, F (a x) := by
    rw [← sum_equiv (G := H) fun y => F (natFun a y)]
    simp only [natFun_equiv]
  refine liftListCheck_sound hc (natFun a) hb hinv ?_ (fun y g hy hg => addIdx_lt hy hg)
    (fun g hg0 hg => ?_) (fun i hi k hk => ?_)
  · rw [hsum fun x => x * x]
    exact hd.sq
  · obtain ⟨gH, rfl⟩ := exists_equiv_eq hg
    have hne : gH ≠ 0 := by
      rintro rfl
      rw [Indexed.equiv_zero] at hg0
      omega
    rw [← hd.corr gH hne,
      ← sum_equiv (G := H) fun y => natFun a y * natFun a (Indexed.addIdx H y (Indexed.equiv gH))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Indexed.equiv_add, natFun_equiv, natFun_equiv]
  · simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [List.getD_cons_zero] at hk ⊢
      rw [← natFun_fibreSum φ₁ qn₁ hq₁ hk]
      simp [List.getD_eq_getElem?_getD, hk]
    · simp only [List.getD_cons_succ, List.getD_cons_zero] at hk ⊢
      rw [← natFun_fibreSum φ₂ qn₂ hq₂ hk]
      simp [List.getD_eq_getElem?_getD, hk]

end Lift

end QuotLift

end SignedDifferenceSets
