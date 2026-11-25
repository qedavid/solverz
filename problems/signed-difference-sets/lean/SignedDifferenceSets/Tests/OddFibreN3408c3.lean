module

public import SignedDifferenceSets.Tests.OddFibreN3408c2

/-!
# OddFibreN3408, the complete list of contractions, chunk 3 of 3

Split from `OddFibreN3408` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.OddFibreTests

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

theorem tn3408Pc_p0_4_s17 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 76 77 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s18 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 77 78 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s19 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 78 82 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s20 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 82 85 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s21 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 85 88 = true := by
  decide +kernel

theorem tn3408Pc_p0_4 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 128 64
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PcY1_0, tn3408PcY2_4] tn3408Lc) = true :=
  liftCheck_of_slices (d := 4)
    [10, 17, 23, 35, 36, 39, 43, 45, 47, 48, 53, 58, 66, 68, 73, 74, 76, 77, 78, 82, 85, 88]
    tn3408Pc_p0_4_top <|
    .cons tn3408Pc_p0_4_s0 <|
    .cons tn3408Pc_p0_4_s1 <|
    .cons tn3408Pc_p0_4_s2 <|
    .cons tn3408Pc_p0_4_s3 <|
    .cons tn3408Pc_p0_4_s4 <|
    .cons tn3408Pc_p0_4_s5 <|
    .cons tn3408Pc_p0_4_s6 <|
    .cons tn3408Pc_p0_4_s7 <|
    .cons tn3408Pc_p0_4_s8 <|
    .cons tn3408Pc_p0_4_s9 <|
    .cons tn3408Pc_p0_4_s10 <|
    .cons tn3408Pc_p0_4_s11 <|
    .cons tn3408Pc_p0_4_s12 <|
    .cons tn3408Pc_p0_4_s13 <|
    .cons tn3408Pc_p0_4_s14 <|
    .cons tn3408Pc_p0_4_s15 <|
    .cons tn3408Pc_p0_4_s16 <|
    .cons tn3408Pc_p0_4_s17 <|
    .cons tn3408Pc_p0_4_s18 <|
    .cons tn3408Pc_p0_4_s19 <|
    .cons tn3408Pc_p0_4_s20 <|
    .cons tn3408Pc_p0_4_s21 <|
    .single

theorem tn3408Pc_p0_5_top :
    liftTop [63] 2 2 128 [9] [7] tn3408PcY1_0 tn3408PcY2_5 4 99 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s0 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 0 11 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s1 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 11 19 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s2 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 19 36 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s3 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 36 39 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s4 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 39 42 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s5 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 42 47 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s6 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 47 49 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s7 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 49 51 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s8 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 51 52 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s9 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 52 54 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s10 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 54 59 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s11 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 59 69 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s12 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 69 73 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s13 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 73 76 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s14 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 76 82 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s15 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 82 83 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s16 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 83 85 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s17 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 85 86 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s18 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 86 88 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s19 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 88 93 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s20 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 93 97 = true := by
  decide +kernel

theorem tn3408Pc_p0_5_s21 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_5 tn3408Lc 4 97 99 = true := by
  decide +kernel

theorem tn3408Pc_p0_5 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 128 64
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PcY1_0, tn3408PcY2_5] tn3408Lc) = true :=
  liftCheck_of_slices (d := 4)
    [11, 19, 36, 39, 42, 47, 49, 51, 52, 54, 59, 69, 73, 76, 82, 83, 85, 86, 88, 93, 97, 99]
    tn3408Pc_p0_5_top <|
    .cons tn3408Pc_p0_5_s0 <|
    .cons tn3408Pc_p0_5_s1 <|
    .cons tn3408Pc_p0_5_s2 <|
    .cons tn3408Pc_p0_5_s3 <|
    .cons tn3408Pc_p0_5_s4 <|
    .cons tn3408Pc_p0_5_s5 <|
    .cons tn3408Pc_p0_5_s6 <|
    .cons tn3408Pc_p0_5_s7 <|
    .cons tn3408Pc_p0_5_s8 <|
    .cons tn3408Pc_p0_5_s9 <|
    .cons tn3408Pc_p0_5_s10 <|
    .cons tn3408Pc_p0_5_s11 <|
    .cons tn3408Pc_p0_5_s12 <|
    .cons tn3408Pc_p0_5_s13 <|
    .cons tn3408Pc_p0_5_s14 <|
    .cons tn3408Pc_p0_5_s15 <|
    .cons tn3408Pc_p0_5_s16 <|
    .cons tn3408Pc_p0_5_s17 <|
    .cons tn3408Pc_p0_5_s18 <|
    .cons tn3408Pc_p0_5_s19 <|
    .cons tn3408Pc_p0_5_s20 <|
    .cons tn3408Pc_p0_5_s21 <|
    .single

theorem tn3408Pc_p0_6_top :
    liftTop [63] 2 2 128 [9] [7] tn3408PcY1_0 tn3408PcY2_6 4 86 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s0 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 0 12 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s1 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 12 17 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s2 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 17 30 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s3 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 30 34 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s4 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 34 39 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s5 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 39 43 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s6 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 43 44 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s7 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 44 47 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s8 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 47 48 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s9 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 48 51 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s10 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 51 56 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s11 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 56 63 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s12 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 63 66 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s13 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 66 70 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s14 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 70 72 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s15 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 72 73 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s16 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 73 76 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s17 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 76 77 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s18 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 77 80 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s19 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 80 83 = true := by
  decide +kernel

theorem tn3408Pc_p0_6_s20 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_6 tn3408Lc 4 83 86 = true := by
  decide +kernel

theorem tn3408Pc_p0_6 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 128 64
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PcY1_0, tn3408PcY2_6] tn3408Lc) = true :=
  liftCheck_of_slices (d := 4)
    [12, 17, 30, 34, 39, 43, 44, 47, 48, 51, 56, 63, 66, 70, 72, 73, 76, 77, 80, 83, 86]
    tn3408Pc_p0_6_top <|
    .cons tn3408Pc_p0_6_s0 <|
    .cons tn3408Pc_p0_6_s1 <|
    .cons tn3408Pc_p0_6_s2 <|
    .cons tn3408Pc_p0_6_s3 <|
    .cons tn3408Pc_p0_6_s4 <|
    .cons tn3408Pc_p0_6_s5 <|
    .cons tn3408Pc_p0_6_s6 <|
    .cons tn3408Pc_p0_6_s7 <|
    .cons tn3408Pc_p0_6_s8 <|
    .cons tn3408Pc_p0_6_s9 <|
    .cons tn3408Pc_p0_6_s10 <|
    .cons tn3408Pc_p0_6_s11 <|
    .cons tn3408Pc_p0_6_s12 <|
    .cons tn3408Pc_p0_6_s13 <|
    .cons tn3408Pc_p0_6_s14 <|
    .cons tn3408Pc_p0_6_s15 <|
    .cons tn3408Pc_p0_6_s16 <|
    .cons tn3408Pc_p0_6_s17 <|
    .cons tn3408Pc_p0_6_s18 <|
    .cons tn3408Pc_p0_6_s19 <|
    .cons tn3408Pc_p0_6_s20 <|
    .single

/-- tn3408Pc: the lifted search, 30156 nodes, 144095 tries. -/
theorem tn3408Pc_complete :
    @ListComplete (Grp [63]) _
      (Grp.fintype [63] (by decide)) (Grp.indexed [63] (by decide))
      2 128 64 96 2 64 tn3408Lc :=
  listComplete_grp (q₁ := [9]) (q₂ := [7]) (c₁ := 7) (c₂ := 9)
    (L₁ := tn3408PcQ1) (L₂ := tn3408PcQ2) (V₁ := tn3408PcV1) (V₂ := tn3408PcV2) _
    (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) <|
    onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ tn3408Pc_p0_0 <|
        onGrp_liftAll_cons₂ tn3408Pc_p0_1 <|
        onGrp_liftAll_cons₂ tn3408Pc_p0_2 <|
        onGrp_liftAll_cons₂ tn3408Pc_p0_3 <|
        onGrp_liftAll_cons₂ tn3408Pc_p0_4 <|
        onGrp_liftAll_cons₂ tn3408Pc_p0_5 <|
        onGrp_liftAll_cons₂ tn3408Pc_p0_6 <|
        onGrp_liftAll_nil₂ (by decide)) <|
    onGrp_liftAll_nil (by decide)

end SignedDifferenceSets.Tests.OddFibreTests
