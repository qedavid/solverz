module

public import SignedDifferenceSets.OddFibreRows.Part13x2

/-!
# Part13, the complete list of channels of order 2, chunk 3 of 4

Split from `Part13` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

theorem n39201Px_p0_3_s15 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 153 157 = true := by
  decide +kernel

theorem n39201Px_p0_3_s16 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 157 166 = true := by
  decide +kernel

theorem n39201Px_p0_3_s17 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 166 168 = true := by
  decide +kernel

theorem n39201Px_p0_3_s18 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 168 171 = true := by
  decide +kernel

theorem n39201Px_p0_3_s19 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 171 174 = true := by
  decide +kernel

theorem n39201Px_p0_3_s20 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 174 181 = true := by
  decide +kernel

theorem n39201Px_p0_3_s21 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 181 186 = true := by
  decide +kernel

theorem n39201Px_p0_3_s22 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 186 199 = true := by
  decide +kernel

theorem n39201Px_p0_3_s23 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 199 215 = true := by
  decide +kernel

theorem n39201Px_p0_3_s24 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 215 267 = true := by
  decide +kernel

theorem n39201Px_p0_3_s25 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_3 n39201Lx 11 267 288 = true := by
  decide +kernel

theorem n39201Px_p0_3 :
    onGrp [189] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [189] [27], [27].prod),
        (LiftSearch.qIdx [189] [7], [7].prod)]
      [n39201PxY1_0, n39201PxY2_3] n39201Lx) = true :=
  liftCheck_of_slices (d := 11)
    [56, 90, 96, 99, 111, 114, 117, 125, 126, 129, 130, 133, 135, 143, 153, 157, 166, 168, 171, 174,
      181, 186, 199, 215, 267, 288]
    n39201Px_p0_3_top <|
    .cons n39201Px_p0_3_s0 <|
    .cons n39201Px_p0_3_s1 <|
    .cons n39201Px_p0_3_s2 <|
    .cons n39201Px_p0_3_s3 <|
    .cons n39201Px_p0_3_s4 <|
    .cons n39201Px_p0_3_s5 <|
    .cons n39201Px_p0_3_s6 <|
    .cons n39201Px_p0_3_s7 <|
    .cons n39201Px_p0_3_s8 <|
    .cons n39201Px_p0_3_s9 <|
    .cons n39201Px_p0_3_s10 <|
    .cons n39201Px_p0_3_s11 <|
    .cons n39201Px_p0_3_s12 <|
    .cons n39201Px_p0_3_s13 <|
    .cons n39201Px_p0_3_s14 <|
    .cons n39201Px_p0_3_s15 <|
    .cons n39201Px_p0_3_s16 <|
    .cons n39201Px_p0_3_s17 <|
    .cons n39201Px_p0_3_s18 <|
    .cons n39201Px_p0_3_s19 <|
    .cons n39201Px_p0_3_s20 <|
    .cons n39201Px_p0_3_s21 <|
    .cons n39201Px_p0_3_s22 <|
    .cons n39201Px_p0_3_s23 <|
    .cons n39201Px_p0_3_s24 <|
    .cons n39201Px_p0_3_s25 <|
    .single

theorem n39201Px_p0_4_top :
    liftTop [189] 2 2 64 [27] [7] n39201PxY1_0 n39201PxY2_4 11 296 = true := by
  decide +kernel

theorem n39201Px_p0_4_s0 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 0 31 = true := by
  decide +kernel

theorem n39201Px_p0_4_s1 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 31 65 = true := by
  decide +kernel

theorem n39201Px_p0_4_s2 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 65 86 = true := by
  decide +kernel

theorem n39201Px_p0_4_s3 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 86 98 = true := by
  decide +kernel

theorem n39201Px_p0_4_s4 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 98 103 = true := by
  decide +kernel

theorem n39201Px_p0_4_s5 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 103 106 = true := by
  decide +kernel

theorem n39201Px_p0_4_s6 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 106 107 = true := by
  decide +kernel

theorem n39201Px_p0_4_s7 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 107 110 = true := by
  decide +kernel

theorem n39201Px_p0_4_s8 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 110 111 = true := by
  decide +kernel

theorem n39201Px_p0_4_s9 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 111 117 = true := by
  decide +kernel

theorem n39201Px_p0_4_s10 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 117 120 = true := by
  decide +kernel

theorem n39201Px_p0_4_s11 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 120 123 = true := by
  decide +kernel

theorem n39201Px_p0_4_s12 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 123 136 = true := by
  decide +kernel

theorem n39201Px_p0_4_s13 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 136 141 = true := by
  decide +kernel

theorem n39201Px_p0_4_s14 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 141 143 = true := by
  decide +kernel

theorem n39201Px_p0_4_s15 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 143 144 = true := by
  decide +kernel

theorem n39201Px_p0_4_s16 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 144 147 = true := by
  decide +kernel

theorem n39201Px_p0_4_s17 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 147 148 = true := by
  decide +kernel

theorem n39201Px_p0_4_s18 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 148 154 = true := by
  decide +kernel

theorem n39201Px_p0_4_s19 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 154 158 = true := by
  decide +kernel

theorem n39201Px_p0_4_s20 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 158 159 = true := by
  decide +kernel

theorem n39201Px_p0_4_s21 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 159 161 = true := by
  decide +kernel

theorem n39201Px_p0_4_s22 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 161 170 = true := by
  decide +kernel

theorem n39201Px_p0_4_s23 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 170 177 = true := by
  decide +kernel

theorem n39201Px_p0_4_s24 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 177 182 = true := by
  decide +kernel

theorem n39201Px_p0_4_s25 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 182 185 = true := by
  decide +kernel

theorem n39201Px_p0_4_s26 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 185 205 = true := by
  decide +kernel

theorem n39201Px_p0_4_s27 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 205 241 = true := by
  decide +kernel

theorem n39201Px_p0_4_s28 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 241 281 = true := by
  decide +kernel

theorem n39201Px_p0_4_s29 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_4 n39201Lx 11 281 296 = true := by
  decide +kernel

theorem n39201Px_p0_4 :
    onGrp [189] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [189] [27], [27].prod),
        (LiftSearch.qIdx [189] [7], [7].prod)]
      [n39201PxY1_0, n39201PxY2_4] n39201Lx) = true :=
  liftCheck_of_slices (d := 11)
    [31, 65, 86, 98, 103, 106, 107, 110, 111, 117, 120, 123, 136, 141, 143, 144, 147, 148, 154, 158,
      159, 161, 170, 177, 182, 185, 205, 241, 281, 296]
    n39201Px_p0_4_top <|
    .cons n39201Px_p0_4_s0 <|
    .cons n39201Px_p0_4_s1 <|
    .cons n39201Px_p0_4_s2 <|
    .cons n39201Px_p0_4_s3 <|
    .cons n39201Px_p0_4_s4 <|
    .cons n39201Px_p0_4_s5 <|
    .cons n39201Px_p0_4_s6 <|
    .cons n39201Px_p0_4_s7 <|
    .cons n39201Px_p0_4_s8 <|
    .cons n39201Px_p0_4_s9 <|
    .cons n39201Px_p0_4_s10 <|
    .cons n39201Px_p0_4_s11 <|
    .cons n39201Px_p0_4_s12 <|
    .cons n39201Px_p0_4_s13 <|
    .cons n39201Px_p0_4_s14 <|
    .cons n39201Px_p0_4_s15 <|
    .cons n39201Px_p0_4_s16 <|
    .cons n39201Px_p0_4_s17 <|
    .cons n39201Px_p0_4_s18 <|
    .cons n39201Px_p0_4_s19 <|
    .cons n39201Px_p0_4_s20 <|
    .cons n39201Px_p0_4_s21 <|
    .cons n39201Px_p0_4_s22 <|
    .cons n39201Px_p0_4_s23 <|
    .cons n39201Px_p0_4_s24 <|
    .cons n39201Px_p0_4_s25 <|
    .cons n39201Px_p0_4_s26 <|
    .cons n39201Px_p0_4_s27 <|
    .cons n39201Px_p0_4_s28 <|
    .cons n39201Px_p0_4_s29 <|
    .single

theorem n39201Px_p0_5_top :
    liftTop [189] 2 2 64 [27] [7] n39201PxY1_0 n39201PxY2_5 11 286 = true := by
  decide +kernel

theorem n39201Px_p0_5_s0 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 0 20 = true := by
  decide +kernel

theorem n39201Px_p0_5_s1 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 20 43 = true := by
  decide +kernel

theorem n39201Px_p0_5_s2 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 43 65 = true := by
  decide +kernel

theorem n39201Px_p0_5_s3 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 65 79 = true := by
  decide +kernel

theorem n39201Px_p0_5_s4 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 79 90 = true := by
  decide +kernel

theorem n39201Px_p0_5_s5 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 90 98 = true := by
  decide +kernel

theorem n39201Px_p0_5_s6 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 98 101 = true := by
  decide +kernel

theorem n39201Px_p0_5_s7 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 101 102 = true := by
  decide +kernel

theorem n39201Px_p0_5_s8 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 102 104 = true := by
  decide +kernel

theorem n39201Px_p0_5_s9 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 104 105 = true := by
  decide +kernel

theorem n39201Px_p0_5_s10 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_5 n39201Lx 11 105 111 = true := by
  decide +kernel

end SignedDifferenceSets.OddFibreRows
