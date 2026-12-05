module

public import SignedDifferenceSets.Tests.OddFibreN3408c1

/-!
# OddFibreN3408, the complete list of contractions, chunk 2 of 3

Split from `OddFibreN3408` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.OddFibreTests

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

theorem tn3408Pc_p0_2_s8 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 44 46 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s9 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 46 47 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s10 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 47 48 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s11 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 48 49 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s12 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 49 52 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s13 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 52 55 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s14 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 55 57 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s15 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 57 63 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s16 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 63 69 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s17 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 69 70 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s18 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 70 72 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s19 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 72 76 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s20 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 76 80 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s21 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 80 81 = true := by
  decide +kernel

theorem tn3408Pc_p0_2 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 128 64
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PcY1_0, tn3408PcY2_2] tn3408Lc) = true :=
  liftCheck_of_slices (d := 4)
    [14, 19, 23, 25, 29, 38, 40, 44, 46, 47, 48, 49, 52, 55, 57, 63, 69, 70, 72, 76, 80, 81]
    tn3408Pc_p0_2_top <|
    .cons tn3408Pc_p0_2_s0 <|
    .cons tn3408Pc_p0_2_s1 <|
    .cons tn3408Pc_p0_2_s2 <|
    .cons tn3408Pc_p0_2_s3 <|
    .cons tn3408Pc_p0_2_s4 <|
    .cons tn3408Pc_p0_2_s5 <|
    .cons tn3408Pc_p0_2_s6 <|
    .cons tn3408Pc_p0_2_s7 <|
    .cons tn3408Pc_p0_2_s8 <|
    .cons tn3408Pc_p0_2_s9 <|
    .cons tn3408Pc_p0_2_s10 <|
    .cons tn3408Pc_p0_2_s11 <|
    .cons tn3408Pc_p0_2_s12 <|
    .cons tn3408Pc_p0_2_s13 <|
    .cons tn3408Pc_p0_2_s14 <|
    .cons tn3408Pc_p0_2_s15 <|
    .cons tn3408Pc_p0_2_s16 <|
    .cons tn3408Pc_p0_2_s17 <|
    .cons tn3408Pc_p0_2_s18 <|
    .cons tn3408Pc_p0_2_s19 <|
    .cons tn3408Pc_p0_2_s20 <|
    .cons tn3408Pc_p0_2_s21 <|
    .single

theorem tn3408Pc_p0_3_top :
    liftTop [63] 2 2 128 [9] [7] tn3408PcY1_0 tn3408PcY2_3 4 79 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s0 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 0 13 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s1 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 13 19 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s2 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 19 23 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s3 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 23 27 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s4 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 27 32 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s5 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 32 39 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s6 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 39 42 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s7 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 42 45 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s8 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 45 46 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s9 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 46 50 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s10 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 50 53 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s11 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 53 56 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s12 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 56 57 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s13 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 57 63 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s14 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 63 68 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s15 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 68 70 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s16 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 70 72 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s17 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 72 76 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s18 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 76 78 = true := by
  decide +kernel

theorem tn3408Pc_p0_3_s19 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_3 tn3408Lc 4 78 79 = true := by
  decide +kernel

theorem tn3408Pc_p0_3 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 128 64
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PcY1_0, tn3408PcY2_3] tn3408Lc) = true :=
  liftCheck_of_slices (d := 4)
    [13, 19, 23, 27, 32, 39, 42, 45, 46, 50, 53, 56, 57, 63, 68, 70, 72, 76, 78, 79]
    tn3408Pc_p0_3_top <|
    .cons tn3408Pc_p0_3_s0 <|
    .cons tn3408Pc_p0_3_s1 <|
    .cons tn3408Pc_p0_3_s2 <|
    .cons tn3408Pc_p0_3_s3 <|
    .cons tn3408Pc_p0_3_s4 <|
    .cons tn3408Pc_p0_3_s5 <|
    .cons tn3408Pc_p0_3_s6 <|
    .cons tn3408Pc_p0_3_s7 <|
    .cons tn3408Pc_p0_3_s8 <|
    .cons tn3408Pc_p0_3_s9 <|
    .cons tn3408Pc_p0_3_s10 <|
    .cons tn3408Pc_p0_3_s11 <|
    .cons tn3408Pc_p0_3_s12 <|
    .cons tn3408Pc_p0_3_s13 <|
    .cons tn3408Pc_p0_3_s14 <|
    .cons tn3408Pc_p0_3_s15 <|
    .cons tn3408Pc_p0_3_s16 <|
    .cons tn3408Pc_p0_3_s17 <|
    .cons tn3408Pc_p0_3_s18 <|
    .cons tn3408Pc_p0_3_s19 <|
    .single

theorem tn3408Pc_p0_4_top :
    liftTop [63] 2 2 128 [9] [7] tn3408PcY1_0 tn3408PcY2_4 4 88 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s0 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 0 10 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s1 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 10 17 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s2 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 17 23 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s3 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 23 35 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s4 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 35 36 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s5 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 36 39 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s6 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 39 43 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s7 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 43 45 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s8 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 45 47 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s9 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 47 48 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s10 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 48 53 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s11 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 53 58 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s12 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 58 66 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s13 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 66 68 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s14 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 68 73 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s15 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 73 74 = true := by
  decide +kernel

theorem tn3408Pc_p0_4_s16 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_4 tn3408Lc 4 74 76 = true := by
  decide +kernel

end SignedDifferenceSets.Tests.OddFibreTests
