module

public import SignedDifferenceSets.OddFibreRows.Part09x1

/-!
# Part09, the complete list of channels of order 2, chunk 2 of 2

Split from `Part09` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

theorem n19397Lx_q2_s19 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 49 52 = true := by
  decide +kernel

theorem n19397Lx_q2_s20 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 52 53 = true := by
  decide +kernel

theorem n19397Lx_q2_s21 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 53 54 = true := by
  decide +kernel

theorem n19397Lx_q2_s22 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 54 56 = true := by
  decide +kernel

theorem n19397Lx_q2_s23 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 56 58 = true := by
  decide +kernel

theorem n19397Lx_q2_s24 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 58 59 = true := by
  decide +kernel

theorem n19397Lx_q2_s25 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 59 64 = true := by
  decide +kernel

theorem n19397Lx_q2_s26 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 64 69 = true := by
  decide +kernel

theorem n19397Lx_q2_s27 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 69 71 = true := by
  decide +kernel

theorem n19397Lx_q2_s28 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 71 77 = true := by
  decide +kernel

theorem n19397Lx_q2 :
    onGrp [3, 9] (fun v add => quotListCheck v add (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8
      n19397LxQ2) = true :=
  quotList_of_slices (d := 3)
    [9, 12, 13, 16, 17, 19, 24, 27, 28, 31, 32, 33, 35, 36, 37, 40, 42, 48, 49, 52, 53, 54, 56, 58,
      59, 64, 69, 71, 77]
    n19397Lx_q2_top <|
    .cons n19397Lx_q2_s0 <|
    .cons n19397Lx_q2_s1 <|
    .cons n19397Lx_q2_s2 <|
    .cons n19397Lx_q2_s3 <|
    .cons n19397Lx_q2_s4 <|
    .cons n19397Lx_q2_s5 <|
    .cons n19397Lx_q2_s6 <|
    .cons n19397Lx_q2_s7 <|
    .cons n19397Lx_q2_s8 <|
    .cons n19397Lx_q2_s9 <|
    .cons n19397Lx_q2_s10 <|
    .cons n19397Lx_q2_s11 <|
    .cons n19397Lx_q2_s12 <|
    .cons n19397Lx_q2_s13 <|
    .cons n19397Lx_q2_s14 <|
    .cons n19397Lx_q2_s15 <|
    .cons n19397Lx_q2_s16 <|
    .cons n19397Lx_q2_s17 <|
    .cons n19397Lx_q2_s18 <|
    .cons n19397Lx_q2_s19 <|
    .cons n19397Lx_q2_s20 <|
    .cons n19397Lx_q2_s21 <|
    .cons n19397Lx_q2_s22 <|
    .cons n19397Lx_q2_s23 <|
    .cons n19397Lx_q2_s24 <|
    .cons n19397Lx_q2_s25 <|
    .cons n19397Lx_q2_s26 <|
    .cons n19397Lx_q2_s27 <|
    .cons n19397Lx_q2_s28 <|
    .single

theorem n19397Lx_p0_0_top :
    liftTop [3, 45] 2 2 64 [1, 45] [3, 9] n19397LxY1_0 n19397LxY2_0 11 9 = true := by
  decide +kernel

theorem n19397Lx_p0_0_s0 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_0 n19397LxY2_0 [] 11 0 3 = true := by
  decide +kernel

theorem n19397Lx_p0_0_s1 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_0 n19397LxY2_0 [] 11 3 5 = true := by
  decide +kernel

theorem n19397Lx_p0_0_s2 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_0 n19397LxY2_0 [] 11 5 6 = true := by
  decide +kernel

theorem n19397Lx_p0_0_s3 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_0 n19397LxY2_0 [] 11 6 7 = true := by
  decide +kernel

theorem n19397Lx_p0_0_s4 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_0 n19397LxY2_0 [] 11 7 9 = true := by
  decide +kernel

theorem n19397Lx_p0_0 :
    onGrp [3, 45] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [3, 45] [1, 45], [1, 45].prod),
        (LiftSearch.qIdx [3, 45] [3, 9], [3, 9].prod)]
      [n19397LxY1_0, n19397LxY2_0] []) = true :=
  liftCheck_of_slices (d := 11)
    [3, 5, 6, 7, 9]
    n19397Lx_p0_0_top <|
    .cons n19397Lx_p0_0_s0 <|
    .cons n19397Lx_p0_0_s1 <|
    .cons n19397Lx_p0_0_s2 <|
    .cons n19397Lx_p0_0_s3 <|
    .cons n19397Lx_p0_0_s4 <|
    .single

theorem n19397Lx_p1_0_top :
    liftTop [3, 45] 2 2 64 [1, 45] [3, 9] n19397LxY1_1 n19397LxY2_0 12 27 = true := by
  decide +kernel

theorem n19397Lx_p1_0_s0 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_1 n19397LxY2_0 [] 12 0 8 = true := by
  decide +kernel

theorem n19397Lx_p1_0_s1 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_1 n19397LxY2_0 [] 12 8 12 = true := by
  decide +kernel

theorem n19397Lx_p1_0_s2 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_1 n19397LxY2_0 [] 12 12 15 = true := by
  decide +kernel

theorem n19397Lx_p1_0_s3 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_1 n19397LxY2_0 [] 12 15 21 = true := by
  decide +kernel

theorem n19397Lx_p1_0_s4 :
    liftSlice [3, 45] 2 2 64 0 [1, 45] [3, 9] n19397LxY1_1 n19397LxY2_0 [] 12 21 27 = true := by
  decide +kernel

theorem n19397Lx_p1_0 :
    onGrp [3, 45] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [3, 45] [1, 45], [1, 45].prod),
        (LiftSearch.qIdx [3, 45] [3, 9], [3, 9].prod)]
      [n19397LxY1_1, n19397LxY2_0] []) = true :=
  liftCheck_of_slices (d := 12)
    [8, 12, 15, 21, 27]
    n19397Lx_p1_0_top <|
    .cons n19397Lx_p1_0_s0 <|
    .cons n19397Lx_p1_0_s1 <|
    .cons n19397Lx_p1_0_s2 <|
    .cons n19397Lx_p1_0_s3 <|
    .cons n19397Lx_p1_0_s4 <|
    .single

/-- n19397Lx: the lifted search, 1946 nodes, 9220 tries. -/
theorem n19397Lx_complete :
    @ListComplete (Grp [3, 45]) _
      (Grp.fintype [3, 45] (by decide)) (Grp.indexed [3, 45] (by decide))
      2 64 0 64 2 8 [] :=
  listComplete_grp (q₁ := [1, 45]) (q₂ := [3, 9]) (c₁ := 3) (c₂ := 5)
    (L₁ := n19397LxQ1) (L₂ := n19397LxQ2) (V₁ := n19397LxV1) (V₂ := n19397LxV2) _
    (by decide) (by decide) rfl rfl (by decide) n19397Lx_q1 (by decide +kernel)
    n19397Lx_q2 (by decide +kernel) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n19397Lx_p0_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n19397Lx_p1_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    onGrp_liftAll_nil (by decide)))

end SignedDifferenceSets.OddFibreRows
