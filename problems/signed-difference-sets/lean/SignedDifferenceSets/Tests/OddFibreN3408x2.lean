module

public import SignedDifferenceSets.Tests.OddFibreN3408x1

/-!
# OddFibreN3408, the complete list of channels of order 2, chunk 2 of 3

Split from `OddFibreN3408` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.OddFibreTests

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

theorem tn3408Px_p0_2_s7 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 33 38 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s8 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 38 43 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s9 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 43 56 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s10 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 56 58 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s11 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 58 63 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s12 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 63 65 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s13 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 65 67 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s14 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 67 68 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s15 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 68 69 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s16 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 69 71 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s17 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 71 77 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s18 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 77 80 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s19 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 80 83 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s20 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 83 92 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s21 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 92 97 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s22 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 97 100 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s23 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 100 101 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s24 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 101 103 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s25 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 103 108 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s26 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 108 111 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s27 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 111 123 = true := by
  decide +kernel

theorem tn3408Px_p0_2 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PxY1_0, tn3408PxY2_2] tn3408Lx) = true :=
  liftCheck_of_slices (d := 4)
    [16, 19, 22, 28, 30, 31, 33, 38, 43, 56, 58, 63, 65, 67, 68, 69, 71, 77, 80, 83, 92, 97, 100,
      101, 103, 108, 111, 123]
    tn3408Px_p0_2_top <|
    .cons tn3408Px_p0_2_s0 <|
    .cons tn3408Px_p0_2_s1 <|
    .cons tn3408Px_p0_2_s2 <|
    .cons tn3408Px_p0_2_s3 <|
    .cons tn3408Px_p0_2_s4 <|
    .cons tn3408Px_p0_2_s5 <|
    .cons tn3408Px_p0_2_s6 <|
    .cons tn3408Px_p0_2_s7 <|
    .cons tn3408Px_p0_2_s8 <|
    .cons tn3408Px_p0_2_s9 <|
    .cons tn3408Px_p0_2_s10 <|
    .cons tn3408Px_p0_2_s11 <|
    .cons tn3408Px_p0_2_s12 <|
    .cons tn3408Px_p0_2_s13 <|
    .cons tn3408Px_p0_2_s14 <|
    .cons tn3408Px_p0_2_s15 <|
    .cons tn3408Px_p0_2_s16 <|
    .cons tn3408Px_p0_2_s17 <|
    .cons tn3408Px_p0_2_s18 <|
    .cons tn3408Px_p0_2_s19 <|
    .cons tn3408Px_p0_2_s20 <|
    .cons tn3408Px_p0_2_s21 <|
    .cons tn3408Px_p0_2_s22 <|
    .cons tn3408Px_p0_2_s23 <|
    .cons tn3408Px_p0_2_s24 <|
    .cons tn3408Px_p0_2_s25 <|
    .cons tn3408Px_p0_2_s26 <|
    .cons tn3408Px_p0_2_s27 <|
    .single

theorem tn3408Px_p0_3_top :
    liftTop [63] 2 2 64 [9] [7] tn3408PxY1_0 tn3408PxY2_3 4 119 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s0 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 0 11 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s1 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 11 17 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s2 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 17 18 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s3 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 18 21 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s4 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 21 23 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s5 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 23 28 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s6 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 28 31 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s7 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 31 42 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s8 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 42 49 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s9 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 49 52 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s10 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 52 53 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s11 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 53 56 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s12 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 56 57 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s13 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 57 60 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s14 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 60 67 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s15 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 67 68 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s16 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 68 71 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s17 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 71 74 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s18 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 74 89 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s19 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 89 91 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s20 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 91 97 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s21 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 97 102 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s22 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 102 106 = true := by
  decide +kernel

theorem tn3408Px_p0_3_s23 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_3 tn3408Lx 4 106 119 = true := by
  decide +kernel

theorem tn3408Px_p0_3 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PxY1_0, tn3408PxY2_3] tn3408Lx) = true :=
  liftCheck_of_slices (d := 4)
    [11, 17, 18, 21, 23, 28, 31, 42, 49, 52, 53, 56, 57, 60, 67, 68, 71, 74, 89, 91, 97, 102, 106,
      119]
    tn3408Px_p0_3_top <|
    .cons tn3408Px_p0_3_s0 <|
    .cons tn3408Px_p0_3_s1 <|
    .cons tn3408Px_p0_3_s2 <|
    .cons tn3408Px_p0_3_s3 <|
    .cons tn3408Px_p0_3_s4 <|
    .cons tn3408Px_p0_3_s5 <|
    .cons tn3408Px_p0_3_s6 <|
    .cons tn3408Px_p0_3_s7 <|
    .cons tn3408Px_p0_3_s8 <|
    .cons tn3408Px_p0_3_s9 <|
    .cons tn3408Px_p0_3_s10 <|
    .cons tn3408Px_p0_3_s11 <|
    .cons tn3408Px_p0_3_s12 <|
    .cons tn3408Px_p0_3_s13 <|
    .cons tn3408Px_p0_3_s14 <|
    .cons tn3408Px_p0_3_s15 <|
    .cons tn3408Px_p0_3_s16 <|
    .cons tn3408Px_p0_3_s17 <|
    .cons tn3408Px_p0_3_s18 <|
    .cons tn3408Px_p0_3_s19 <|
    .cons tn3408Px_p0_3_s20 <|
    .cons tn3408Px_p0_3_s21 <|
    .cons tn3408Px_p0_3_s22 <|
    .cons tn3408Px_p0_3_s23 <|
    .single

theorem tn3408Px_p0_4_top :
    liftTop [63] 2 2 64 [9] [7] tn3408PxY1_0 tn3408PxY2_4 4 119 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s0 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 0 12 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s1 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 12 18 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s2 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 18 20 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s3 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 20 34 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s4 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 34 39 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s5 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 39 42 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s6 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 42 45 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s7 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 45 51 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s8 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 51 52 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s9 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 52 55 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s10 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 55 56 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s11 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 56 59 = true := by
  decide +kernel

theorem tn3408Px_p0_4_s12 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_4 tn3408Lx 4 59 67 = true := by
  decide +kernel

end SignedDifferenceSets.Tests.OddFibreTests
