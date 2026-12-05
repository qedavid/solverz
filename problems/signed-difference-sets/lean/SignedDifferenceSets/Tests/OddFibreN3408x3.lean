module

public import SignedDifferenceSets.Tests.OddFibreN3408x2

/-!
# OddFibreN3408, the complete list of channels of order 2, chunk 3 of 3

Split from `OddFibreN3408` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.OddFibreTests

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

theorem tn3408Px_p0_4_s13 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 67 80 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s14 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 80 84 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s15 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 84 89 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s16 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 89 90 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s17 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 90 93 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s18 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 93 94 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s19 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 94 100 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s20 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 100 111 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s21 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 111 119 = true := by
  decide +kernel

theorem tn3408Px_p0_4 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PxY1_0, tn3408PxY2_4] tn3408Lx) = true :=
  liftCheck_of_slices (d := 4)
    [12, 18, 20, 34, 39, 42, 45, 51, 52, 55, 56, 59, 67, 80, 84, 89, 90, 93, 94, 100, 111, 119]
    tn3408Px_p0_4_top <|
    .cons tn3408Px_p0_4_s0 <|
    .cons tn3408Px_p0_4_s1 <|
    .cons tn3408Px_p0_4_s2 <|
    .cons tn3408Px_p0_4_s3 <|
    .cons tn3408Px_p0_4_s4 <|
    .cons tn3408Px_p0_4_s5 <|
    .cons tn3408Px_p0_4_s6 <|
    .cons tn3408Px_p0_4_s7 <|
    .cons tn3408Px_p0_4_s8 <|
    .cons tn3408Px_p0_4_s9 <|
    .cons tn3408Px_p0_4_s10 <|
    .cons tn3408Px_p0_4_s11 <|
    .cons tn3408Px_p0_4_s12 <|
    .cons tn3408Px_p0_4_s13 <|
    .cons tn3408Px_p0_4_s14 <|
    .cons tn3408Px_p0_4_s15 <|
    .cons tn3408Px_p0_4_s16 <|
    .cons tn3408Px_p0_4_s17 <|
    .cons tn3408Px_p0_4_s18 <|
    .cons tn3408Px_p0_4_s19 <|
    .cons tn3408Px_p0_4_s20 <|
    .cons tn3408Px_p0_4_s21 <|
    .single

theorem tn3408Px_p0_5_top :
    liftTop [63] 2 2 64 [9] [7] tn3408PxY1_0 tn3408PxY2_5 4 126 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s0 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 0 10 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s1 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 10 18 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s2 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 18 23 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s3 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 23 37 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s4 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 37 39 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s5 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 39 40 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s6 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 40 42 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s7 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 42 48 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s8 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 48 50 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s9 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 50 51 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s10 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 51 53 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s11 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 53 54 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s12 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 54 57 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s13 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 57 65 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s14 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 65 78 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s15 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 78 81 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s16 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 81 84 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s17 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 84 90 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s18 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 90 91 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s19 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 91 93 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s20 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 93 94 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s21 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 94 101 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s22 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 101 107 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s23 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 107 120 = true := by
  decide +kernel

theorem tn3408Px_p0_5_s24 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_5 tn3408Lx 4 120 126 = true := by
  decide +kernel

theorem tn3408Px_p0_5 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PxY1_0, tn3408PxY2_5] tn3408Lx) = true :=
  liftCheck_of_slices (d := 4)
    [10, 18, 23, 37, 39, 40, 42, 48, 50, 51, 53, 54, 57, 65, 78, 81, 84, 90, 91, 93, 94, 101, 107,
      120, 126]
    tn3408Px_p0_5_top <|
    .cons tn3408Px_p0_5_s0 <|
    .cons tn3408Px_p0_5_s1 <|
    .cons tn3408Px_p0_5_s2 <|
    .cons tn3408Px_p0_5_s3 <|
    .cons tn3408Px_p0_5_s4 <|
    .cons tn3408Px_p0_5_s5 <|
    .cons tn3408Px_p0_5_s6 <|
    .cons tn3408Px_p0_5_s7 <|
    .cons tn3408Px_p0_5_s8 <|
    .cons tn3408Px_p0_5_s9 <|
    .cons tn3408Px_p0_5_s10 <|
    .cons tn3408Px_p0_5_s11 <|
    .cons tn3408Px_p0_5_s12 <|
    .cons tn3408Px_p0_5_s13 <|
    .cons tn3408Px_p0_5_s14 <|
    .cons tn3408Px_p0_5_s15 <|
    .cons tn3408Px_p0_5_s16 <|
    .cons tn3408Px_p0_5_s17 <|
    .cons tn3408Px_p0_5_s18 <|
    .cons tn3408Px_p0_5_s19 <|
    .cons tn3408Px_p0_5_s20 <|
    .cons tn3408Px_p0_5_s21 <|
    .cons tn3408Px_p0_5_s22 <|
    .cons tn3408Px_p0_5_s23 <|
    .cons tn3408Px_p0_5_s24 <|
    .single

theorem tn3408Px_p0_6_top :
    liftTop [63] 2 2 64 [9] [7] tn3408PxY1_0 tn3408PxY2_6 4 126 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s0 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 0 10 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s1 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 10 13 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s2 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 13 22 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s3 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 22 30 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s4 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 30 33 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s5 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 33 41 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s6 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 41 42 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s7 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 42 45 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s8 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 45 46 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s9 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 46 49 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s10 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 49 51 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s11 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 51 59 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s12 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 59 69 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s13 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 69 73 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s14 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 73 82 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s15 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 82 84 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s16 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 84 87 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s17 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 87 90 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s18 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 90 97 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s19 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 97 102 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s20 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 102 115 = true := by
  decide +kernel

theorem tn3408Px_p0_6_s21 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_6 tn3408Lx 4 115 126 = true := by
  decide +kernel

theorem tn3408Px_p0_6 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PxY1_0, tn3408PxY2_6] tn3408Lx) = true :=
  liftCheck_of_slices (d := 4)
    [10, 13, 22, 30, 33, 41, 42, 45, 46, 49, 51, 59, 69, 73, 82, 84, 87, 90, 97, 102, 115, 126]
    tn3408Px_p0_6_top <|
    .cons tn3408Px_p0_6_s0 <|
    .cons tn3408Px_p0_6_s1 <|
    .cons tn3408Px_p0_6_s2 <|
    .cons tn3408Px_p0_6_s3 <|
    .cons tn3408Px_p0_6_s4 <|
    .cons tn3408Px_p0_6_s5 <|
    .cons tn3408Px_p0_6_s6 <|
    .cons tn3408Px_p0_6_s7 <|
    .cons tn3408Px_p0_6_s8 <|
    .cons tn3408Px_p0_6_s9 <|
    .cons tn3408Px_p0_6_s10 <|
    .cons tn3408Px_p0_6_s11 <|
    .cons tn3408Px_p0_6_s12 <|
    .cons tn3408Px_p0_6_s13 <|
    .cons tn3408Px_p0_6_s14 <|
    .cons tn3408Px_p0_6_s15 <|
    .cons tn3408Px_p0_6_s16 <|
    .cons tn3408Px_p0_6_s17 <|
    .cons tn3408Px_p0_6_s18 <|
    .cons tn3408Px_p0_6_s19 <|
    .cons tn3408Px_p0_6_s20 <|
    .cons tn3408Px_p0_6_s21 <|
    .single

/-- tn3408Px: the lifted search, 36740 nodes, 174280 tries. -/
theorem tn3408Px_complete :
    @ListComplete (Grp [63]) _
      (Grp.fintype [63] (by decide)) (Grp.indexed [63] (by decide))
      2 64 0 64 2 8 tn3408Lx :=
  listComplete_grp (q₁ := [9]) (q₂ := [7]) (c₁ := 7) (c₂ := 9)
    (L₁ := tn3408PxQ1) (L₂ := tn3408PxQ2) (V₁ := tn3408PxV1) (V₂ := tn3408PxV2) _
    (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) <|
    onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ tn3408Px_p0_0 <|
        onGrp_liftAll_cons₂ tn3408Px_p0_1 <|
        onGrp_liftAll_cons₂ tn3408Px_p0_2 <|
        onGrp_liftAll_cons₂ tn3408Px_p0_3 <|
        onGrp_liftAll_cons₂ tn3408Px_p0_4 <|
        onGrp_liftAll_cons₂ tn3408Px_p0_5 <|
        onGrp_liftAll_cons₂ tn3408Px_p0_6 <|
        onGrp_liftAll_nil₂ (by decide)) <|
    onGrp_liftAll_nil (by decide)

end SignedDifferenceSets.Tests.OddFibreTests
