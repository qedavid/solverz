module

public import SignedDifferenceSets.OddFibreRows.Part13x1

/-!
# Part13, the complete list of channels of order 2, chunk 2 of 4

Split from `Part13` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

theorem n39201Px_p0_1_s27 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 197 203 = true := by
  decide +kernel

theorem n39201Px_p0_1_s28 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 203 216 = true := by
  decide +kernel

theorem n39201Px_p0_1_s29 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 216 233 = true := by
  decide +kernel

theorem n39201Px_p0_1_s30 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 233 255 = true := by
  decide +kernel

theorem n39201Px_p0_1_s31 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 255 276 = true := by
  decide +kernel

theorem n39201Px_p0_1_s32 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 276 294 = true := by
  decide +kernel

theorem n39201Px_p0_1 :
    onGrp [189] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [189] [27], [27].prod),
        (LiftSearch.qIdx [189] [7], [7].prod)]
      [n39201PxY1_0, n39201PxY2_1] n39201Lx) = true :=
  liftCheck_of_slices (d := 11)
    [20, 43, 65, 86, 105, 112, 115, 121, 133, 135, 136, 138, 144, 146, 147, 149, 150, 153, 161, 174,
      177, 180, 186, 187, 189, 190, 197, 203, 216, 233, 255, 276, 294]
    n39201Px_p0_1_top <|
    .cons n39201Px_p0_1_s0 <|
    .cons n39201Px_p0_1_s1 <|
    .cons n39201Px_p0_1_s2 <|
    .cons n39201Px_p0_1_s3 <|
    .cons n39201Px_p0_1_s4 <|
    .cons n39201Px_p0_1_s5 <|
    .cons n39201Px_p0_1_s6 <|
    .cons n39201Px_p0_1_s7 <|
    .cons n39201Px_p0_1_s8 <|
    .cons n39201Px_p0_1_s9 <|
    .cons n39201Px_p0_1_s10 <|
    .cons n39201Px_p0_1_s11 <|
    .cons n39201Px_p0_1_s12 <|
    .cons n39201Px_p0_1_s13 <|
    .cons n39201Px_p0_1_s14 <|
    .cons n39201Px_p0_1_s15 <|
    .cons n39201Px_p0_1_s16 <|
    .cons n39201Px_p0_1_s17 <|
    .cons n39201Px_p0_1_s18 <|
    .cons n39201Px_p0_1_s19 <|
    .cons n39201Px_p0_1_s20 <|
    .cons n39201Px_p0_1_s21 <|
    .cons n39201Px_p0_1_s22 <|
    .cons n39201Px_p0_1_s23 <|
    .cons n39201Px_p0_1_s24 <|
    .cons n39201Px_p0_1_s25 <|
    .cons n39201Px_p0_1_s26 <|
    .cons n39201Px_p0_1_s27 <|
    .cons n39201Px_p0_1_s28 <|
    .cons n39201Px_p0_1_s29 <|
    .cons n39201Px_p0_1_s30 <|
    .cons n39201Px_p0_1_s31 <|
    .cons n39201Px_p0_1_s32 <|
    .single

theorem n39201Px_p0_2_top :
    liftTop [189] 2 2 64 [27] [7] n39201PxY1_0 n39201PxY2_2 11 198 = true := by
  decide +kernel

theorem n39201Px_p0_2_s0 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 0 27 = true := by
  decide +kernel

theorem n39201Px_p0_2_s1 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 27 46 = true := by
  decide +kernel

theorem n39201Px_p0_2_s2 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 46 55 = true := by
  decide +kernel

theorem n39201Px_p0_2_s3 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 55 58 = true := by
  decide +kernel

theorem n39201Px_p0_2_s4 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 58 64 = true := by
  decide +kernel

theorem n39201Px_p0_2_s5 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 64 67 = true := by
  decide +kernel

theorem n39201Px_p0_2_s6 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 67 68 = true := by
  decide +kernel

theorem n39201Px_p0_2_s7 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 68 70 = true := by
  decide +kernel

theorem n39201Px_p0_2_s8 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 70 75 = true := by
  decide +kernel

theorem n39201Px_p0_2_s9 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 75 80 = true := by
  decide +kernel

theorem n39201Px_p0_2_s10 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 80 93 = true := by
  decide +kernel

theorem n39201Px_p0_2_s11 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 93 95 = true := by
  decide +kernel

theorem n39201Px_p0_2_s12 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 95 100 = true := by
  decide +kernel

theorem n39201Px_p0_2_s13 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 100 102 = true := by
  decide +kernel

theorem n39201Px_p0_2_s14 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 102 104 = true := by
  decide +kernel

theorem n39201Px_p0_2_s15 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 104 105 = true := by
  decide +kernel

theorem n39201Px_p0_2_s16 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 105 106 = true := by
  decide +kernel

theorem n39201Px_p0_2_s17 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 106 108 = true := by
  decide +kernel

theorem n39201Px_p0_2_s18 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 108 114 = true := by
  decide +kernel

theorem n39201Px_p0_2_s19 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 114 117 = true := by
  decide +kernel

theorem n39201Px_p0_2_s20 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 117 120 = true := by
  decide +kernel

theorem n39201Px_p0_2_s21 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 120 129 = true := by
  decide +kernel

theorem n39201Px_p0_2_s22 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 129 134 = true := by
  decide +kernel

theorem n39201Px_p0_2_s23 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 134 137 = true := by
  decide +kernel

theorem n39201Px_p0_2_s24 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 137 138 = true := by
  decide +kernel

theorem n39201Px_p0_2_s25 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 138 140 = true := by
  decide +kernel

theorem n39201Px_p0_2_s26 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 140 145 = true := by
  decide +kernel

theorem n39201Px_p0_2_s27 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 145 148 = true := by
  decide +kernel

theorem n39201Px_p0_2_s28 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 148 163 = true := by
  decide +kernel

theorem n39201Px_p0_2_s29 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 163 189 = true := by
  decide +kernel

theorem n39201Px_p0_2_s30 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_2 n39201Lx 11 189 198 = true := by
  decide +kernel

theorem n39201Px_p0_2 :
    onGrp [189] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [189] [27], [27].prod),
        (LiftSearch.qIdx [189] [7], [7].prod)]
      [n39201PxY1_0, n39201PxY2_2] n39201Lx) = true :=
  liftCheck_of_slices (d := 11)
    [27, 46, 55, 58, 64, 67, 68, 70, 75, 80, 93, 95, 100, 102, 104, 105, 106, 108, 114, 117, 120,
      129, 134, 137, 138, 140, 145, 148, 163, 189, 198]
    n39201Px_p0_2_top <|
    .cons n39201Px_p0_2_s0 <|
    .cons n39201Px_p0_2_s1 <|
    .cons n39201Px_p0_2_s2 <|
    .cons n39201Px_p0_2_s3 <|
    .cons n39201Px_p0_2_s4 <|
    .cons n39201Px_p0_2_s5 <|
    .cons n39201Px_p0_2_s6 <|
    .cons n39201Px_p0_2_s7 <|
    .cons n39201Px_p0_2_s8 <|
    .cons n39201Px_p0_2_s9 <|
    .cons n39201Px_p0_2_s10 <|
    .cons n39201Px_p0_2_s11 <|
    .cons n39201Px_p0_2_s12 <|
    .cons n39201Px_p0_2_s13 <|
    .cons n39201Px_p0_2_s14 <|
    .cons n39201Px_p0_2_s15 <|
    .cons n39201Px_p0_2_s16 <|
    .cons n39201Px_p0_2_s17 <|
    .cons n39201Px_p0_2_s18 <|
    .cons n39201Px_p0_2_s19 <|
    .cons n39201Px_p0_2_s20 <|
    .cons n39201Px_p0_2_s21 <|
    .cons n39201Px_p0_2_s22 <|
    .cons n39201Px_p0_2_s23 <|
    .cons n39201Px_p0_2_s24 <|
    .cons n39201Px_p0_2_s25 <|
    .cons n39201Px_p0_2_s26 <|
    .cons n39201Px_p0_2_s27 <|
    .cons n39201Px_p0_2_s28 <|
    .cons n39201Px_p0_2_s29 <|
    .cons n39201Px_p0_2_s30 <|
    .single

theorem n39201Px_p0_3_top :
    liftTop [189] 2 2 64 [27] [7] n39201PxY1_0 n39201PxY2_3 11 288 = true := by
  decide +kernel

theorem n39201Px_p0_3_s0 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 0 56 = true := by
  decide +kernel

theorem n39201Px_p0_3_s1 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 56 90 = true := by
  decide +kernel

theorem n39201Px_p0_3_s2 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 90 96 = true := by
  decide +kernel

theorem n39201Px_p0_3_s3 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 96 99 = true := by
  decide +kernel

theorem n39201Px_p0_3_s4 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 99 111 = true := by
  decide +kernel

theorem n39201Px_p0_3_s5 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 111 114 = true := by
  decide +kernel

theorem n39201Px_p0_3_s6 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 114 117 = true := by
  decide +kernel

theorem n39201Px_p0_3_s7 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 117 125 = true := by
  decide +kernel

theorem n39201Px_p0_3_s8 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 125 126 = true := by
  decide +kernel

theorem n39201Px_p0_3_s9 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 126 129 = true := by
  decide +kernel

theorem n39201Px_p0_3_s10 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 129 130 = true := by
  decide +kernel

theorem n39201Px_p0_3_s11 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 130 133 = true := by
  decide +kernel

theorem n39201Px_p0_3_s12 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 133 135 = true := by
  decide +kernel

theorem n39201Px_p0_3_s13 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 135 143 = true := by
  decide +kernel

theorem n39201Px_p0_3_s14 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 143 153 = true := by
  decide +kernel

end SignedDifferenceSets.OddFibreRows
