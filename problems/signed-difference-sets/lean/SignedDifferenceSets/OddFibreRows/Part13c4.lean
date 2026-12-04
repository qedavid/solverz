module

public import SignedDifferenceSets.OddFibreRows.Part13c3

/-!
# Part13, the complete list of contractions, chunk 4 of 4

Split from `Part13` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

theorem n39201Pc_p0_5_s19 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_5 n39201Lc 8 34 35 = true := by
  decide +kernel

theorem n39201Pc_p0_5_s20 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_5 n39201Lc 8 35 38 = true := by
  decide +kernel

theorem n39201Pc_p0_5_s21 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_5 n39201Lc 8 38 42 = true := by
  decide +kernel

theorem n39201Pc_p0_5_s22 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_5 n39201Lc 8 42 43 = true := by
  decide +kernel

theorem n39201Pc_p0_5_s23 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_5 n39201Lc 8 43 44 = true := by
  decide +kernel

theorem n39201Pc_p0_5_s24 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_5 n39201Lc 8 44 45 = true := by
  decide +kernel

theorem n39201Pc_p0_5 :
    onGrp [189] (fun v add => liftListCheck v add 2 2 84 20
      [(LiftSearch.qIdx [189] [27], [27].prod),
        (LiftSearch.qIdx [189] [7], [7].prod)]
      [n39201PcY1_0, n39201PcY2_5] n39201Lc) = true :=
  liftCheck_of_slices (d := 8)
    [1, 2, 4, 5, 7, 8, 11, 13, 14, 15, 21, 22, 24, 25, 27, 28, 31, 33, 34, 35, 38, 42, 43, 44, 45]
    n39201Pc_p0_5_top <|
    .cons n39201Pc_p0_5_s0 <|
    .cons n39201Pc_p0_5_s1 <|
    .cons n39201Pc_p0_5_s2 <|
    .cons n39201Pc_p0_5_s3 <|
    .cons n39201Pc_p0_5_s4 <|
    .cons n39201Pc_p0_5_s5 <|
    .cons n39201Pc_p0_5_s6 <|
    .cons n39201Pc_p0_5_s7 <|
    .cons n39201Pc_p0_5_s8 <|
    .cons n39201Pc_p0_5_s9 <|
    .cons n39201Pc_p0_5_s10 <|
    .cons n39201Pc_p0_5_s11 <|
    .cons n39201Pc_p0_5_s12 <|
    .cons n39201Pc_p0_5_s13 <|
    .cons n39201Pc_p0_5_s14 <|
    .cons n39201Pc_p0_5_s15 <|
    .cons n39201Pc_p0_5_s16 <|
    .cons n39201Pc_p0_5_s17 <|
    .cons n39201Pc_p0_5_s18 <|
    .cons n39201Pc_p0_5_s19 <|
    .cons n39201Pc_p0_5_s20 <|
    .cons n39201Pc_p0_5_s21 <|
    .cons n39201Pc_p0_5_s22 <|
    .cons n39201Pc_p0_5_s23 <|
    .cons n39201Pc_p0_5_s24 <|
    .single

theorem n39201Pc_p0_6_top :
    liftTop [189] 2 2 84 [27] [7] n39201PcY1_0 n39201PcY2_6 9 108 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s0 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 0 3 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s1 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 3 4 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s2 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 4 6 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s3 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 6 9 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s4 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 9 12 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s5 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 12 13 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s6 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 13 15 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s7 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 15 18 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s8 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 18 21 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s9 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 21 22 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s10 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 22 24 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s11 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 24 29 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s12 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 29 32 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s13 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 32 36 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s14 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 36 39 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s15 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 39 40 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s16 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 40 42 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s17 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 42 45 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s18 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 45 48 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s19 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 48 49 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s20 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 49 51 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s21 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 51 54 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s22 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 54 57 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s23 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 57 58 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s24 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 58 60 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s25 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 60 63 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s26 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 63 66 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s27 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 66 67 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s28 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 67 69 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s29 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 69 74 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s30 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 74 77 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s31 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 77 81 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s32 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 81 84 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s33 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 84 85 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s34 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 85 87 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s35 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 87 92 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s36 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 92 95 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s37 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 95 99 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s38 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 99 102 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s39 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 102 103 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s40 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 103 105 = true := by
  decide +kernel

theorem n39201Pc_p0_6_s41 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_6 n39201Lc 9 105 108 = true := by
  decide +kernel

theorem n39201Pc_p0_6 :
    onGrp [189] (fun v add => liftListCheck v add 2 2 84 20
      [(LiftSearch.qIdx [189] [27], [27].prod),
        (LiftSearch.qIdx [189] [7], [7].prod)]
      [n39201PcY1_0, n39201PcY2_6] n39201Lc) = true :=
  liftCheck_of_slices (d := 9)
    [3, 4, 6, 9, 12, 13, 15, 18, 21, 22, 24, 29, 32, 36, 39, 40, 42, 45, 48, 49, 51, 54, 57, 58, 60,
      63, 66, 67, 69, 74, 77, 81, 84, 85, 87, 92, 95, 99, 102, 103, 105, 108]
    n39201Pc_p0_6_top <|
    .cons n39201Pc_p0_6_s0 <|
    .cons n39201Pc_p0_6_s1 <|
    .cons n39201Pc_p0_6_s2 <|
    .cons n39201Pc_p0_6_s3 <|
    .cons n39201Pc_p0_6_s4 <|
    .cons n39201Pc_p0_6_s5 <|
    .cons n39201Pc_p0_6_s6 <|
    .cons n39201Pc_p0_6_s7 <|
    .cons n39201Pc_p0_6_s8 <|
    .cons n39201Pc_p0_6_s9 <|
    .cons n39201Pc_p0_6_s10 <|
    .cons n39201Pc_p0_6_s11 <|
    .cons n39201Pc_p0_6_s12 <|
    .cons n39201Pc_p0_6_s13 <|
    .cons n39201Pc_p0_6_s14 <|
    .cons n39201Pc_p0_6_s15 <|
    .cons n39201Pc_p0_6_s16 <|
    .cons n39201Pc_p0_6_s17 <|
    .cons n39201Pc_p0_6_s18 <|
    .cons n39201Pc_p0_6_s19 <|
    .cons n39201Pc_p0_6_s20 <|
    .cons n39201Pc_p0_6_s21 <|
    .cons n39201Pc_p0_6_s22 <|
    .cons n39201Pc_p0_6_s23 <|
    .cons n39201Pc_p0_6_s24 <|
    .cons n39201Pc_p0_6_s25 <|
    .cons n39201Pc_p0_6_s26 <|
    .cons n39201Pc_p0_6_s27 <|
    .cons n39201Pc_p0_6_s28 <|
    .cons n39201Pc_p0_6_s29 <|
    .cons n39201Pc_p0_6_s30 <|
    .cons n39201Pc_p0_6_s31 <|
    .cons n39201Pc_p0_6_s32 <|
    .cons n39201Pc_p0_6_s33 <|
    .cons n39201Pc_p0_6_s34 <|
    .cons n39201Pc_p0_6_s35 <|
    .cons n39201Pc_p0_6_s36 <|
    .cons n39201Pc_p0_6_s37 <|
    .cons n39201Pc_p0_6_s38 <|
    .cons n39201Pc_p0_6_s39 <|
    .cons n39201Pc_p0_6_s40 <|
    .cons n39201Pc_p0_6_s41 <|
    .single

/-- n39201Pc: the lifted search, 41861 nodes, 201880 tries. -/
theorem n39201Pc_complete :
    @ListComplete (Grp [189]) _
      (Grp.fintype [189] (by decide)) (Grp.indexed [189] (by decide))
      2 84 20 74 2 62 n39201Lc :=
  listComplete_grp (q₁ := [27]) (q₂ := [7]) (c₁ := 7) (c₂ := 27)
    (L₁ := n39201PcQ1) (L₂ := n39201PcQ2) (V₁ := n39201PcV1) (V₂ := n39201PcV2) _
    (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) <|
    onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n39201Pc_p0_0 <|
        onGrp_liftAll_cons₂ n39201Pc_p0_1 <|
        onGrp_liftAll_cons₂ n39201Pc_p0_2 <|
        onGrp_liftAll_cons₂ n39201Pc_p0_3 <|
        onGrp_liftAll_cons₂ n39201Pc_p0_4 <|
        onGrp_liftAll_cons₂ n39201Pc_p0_5 <|
        onGrp_liftAll_cons₂ n39201Pc_p0_6 <|
        onGrp_liftAll_nil₂ (by decide)) <|
    onGrp_liftAll_nil (by decide)

def n39201VLc : List (List ℤ) :=
  []

end SignedDifferenceSets.OddFibreRows
