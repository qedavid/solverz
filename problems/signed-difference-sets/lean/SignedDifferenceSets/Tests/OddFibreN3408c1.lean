module

public import SignedDifferenceSets.OddFibre

/-!
# OddFibreN3408, the complete list of contractions, chunk 1 of 3

Split from `OddFibreN3408` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.OddFibreTests

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

/-- N3408: the `t`-fixed contractions. -/
def tn3408Lc : List (List ℕ) :=
  [[1, 3, 4, 3, 4, 4, 4, 3, 3, 2, 2, 1, 2], [1, 4, 3, 4, 3, 3, 3, 4, 4, 2, 2, 1, 2], [2, 2, 2, 4, 4,
    4, 4, 2, 4, 2, 2, 4, 2], [2, 2, 4, 2, 4, 2, 4, 4, 4, 2, 2, 4, 2], [2, 2, 4, 4, 2, 4, 4, 4, 2, 2,
    2, 4, 2], [2, 3, 3, 2, 4, 4, 3, 4, 3, 4, 0, 4, 2], [2, 4, 2, 2, 4, 4, 2, 4, 4, 2, 2, 4, 2], [2,
    4, 4, 4, 4, 2, 2, 4, 2, 2, 2, 4, 2], [3, 3, 1, 4, 3, 4, 4, 4, 3, 2, 2, 1, 2], [3, 3, 3, 4, 4, 1,
    4, 3, 4, 2, 2, 1, 2], [3, 3, 4, 2, 3, 2, 3, 4, 4, 0, 4, 4, 2], [3, 3, 4, 2, 4, 4, 3, 3, 2, 0, 4,
    4, 2], [3, 3, 4, 3, 1, 3, 4, 4, 4, 2, 2, 1, 2], [3, 4, 3, 3, 4, 4, 3, 4, 1, 2, 2, 1, 2], [3, 4,
    4, 4, 4, 3, 3, 1, 3, 2, 2, 1, 2], [4, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 4, 2], [4, 2, 4, 2, 4, 4, 4,
    2, 2, 2, 2, 4, 2], [4, 2, 4, 4, 2, 2, 4, 2, 4, 2, 2, 4, 2], [4, 3, 2, 2, 3, 4, 3, 3, 4, 0, 4, 4,
    2], [4, 3, 3, 2, 4, 3, 3, 2, 4, 4, 0, 4, 2], [4, 3, 3, 3, 3, 4, 4, 1, 4, 2, 2, 1, 2], [4, 3, 4,
    2, 2, 3, 3, 4, 3, 4, 0, 4, 2], [4, 3, 4, 4, 3, 3, 4, 3, 1, 2, 2, 1, 2], [4, 4, 1, 3, 4, 3, 3, 3,
    4, 2, 2, 1, 2], [4, 4, 2, 4, 2, 2, 2, 4, 4, 2, 2, 4, 2], [4, 4, 2, 4, 4, 4, 2, 2, 2, 2, 2, 4,
    2], [4, 4, 3, 4, 1, 4, 3, 3, 3, 2, 2, 1, 2], [4, 4, 4, 2, 2, 4, 2, 4, 2, 2, 2, 4, 2], [4, 4, 4,
    2, 4, 2, 2, 2, 4, 2, 2, 4, 2], [4, 4, 4, 3, 3, 1, 3, 4, 3, 2, 2, 1, 2]]

/-- tn3408Pc: the coset-sum entries on `Grp [9]` (38 nodes). -/
def tn3408PcQ1 : List (List ℕ) :=
  [[22, 22, 14]]

def tn3408PcY1_0 : List ℤ :=
  [0, 8, 8, 8, 8, 8, 8, 8, 8]

/-- tn3408Pc: their vectors. -/
def tn3408PcV1 : List (List ℤ) :=
  [tn3408PcY1_0]

/-- tn3408Pc: the coset-sum entries on `Grp [7]` (58 nodes). -/
def tn3408PcQ2 : List (List ℕ) :=
  [[24, 29, 31], [24, 30, 28], [26, 26, 34], [26, 30, 22], [29, 24, 31], [30, 24, 28], [30, 26, 22]]

def tn3408PcY2_0 : List ℤ :=
  [13, 6, 6, 11, 6, 11, 11]

def tn3408PcY2_1 : List ℤ :=
  [10, 6, 6, 12, 6, 12, 12]

def tn3408PcY2_2 : List ℤ :=
  [16, 8, 8, 8, 8, 8, 8]

def tn3408PcY2_3 : List ℤ :=
  [4, 8, 8, 12, 8, 12, 12]

def tn3408PcY2_4 : List ℤ :=
  [13, 11, 11, 6, 11, 6, 6]

def tn3408PcY2_5 : List ℤ :=
  [10, 12, 12, 6, 12, 6, 6]

def tn3408PcY2_6 : List ℤ :=
  [4, 12, 12, 8, 12, 8, 8]

/-- tn3408Pc: their vectors. -/
def tn3408PcV2 : List (List ℤ) :=
  [tn3408PcY2_0, tn3408PcY2_1, tn3408PcY2_2, tn3408PcY2_3, tn3408PcY2_4, tn3408PcY2_5, tn3408PcY2_6]

theorem tn3408Pc_p0_0_top :
    liftTop [63] 2 2 128 [9] [7] tn3408PcY1_0 tn3408PcY2_0 4 86 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s0 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 0 11 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s1 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 11 22 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s2 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 22 25 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s3 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 25 27 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s4 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 27 28 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s5 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 28 32 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s6 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 32 34 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s7 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 34 42 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s8 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 42 49 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s9 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 49 52 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s10 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 52 54 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s11 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 54 55 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s12 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 55 60 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s13 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 60 63 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s14 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 63 65 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s15 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 65 66 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s16 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 66 76 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s17 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 76 78 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s18 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 78 82 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s19 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 82 84 = true := by
  decide +kernel

theorem tn3408Pc_p0_0_s20 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_0 tn3408Lc 4 84 86 = true := by
  decide +kernel

theorem tn3408Pc_p0_0 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 128 64
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PcY1_0, tn3408PcY2_0] tn3408Lc) = true :=
  liftCheck_of_slices (d := 4)
    [11, 22, 25, 27, 28, 32, 34, 42, 49, 52, 54, 55, 60, 63, 65, 66, 76, 78, 82, 84, 86]
    tn3408Pc_p0_0_top <|
    .cons tn3408Pc_p0_0_s0 <|
    .cons tn3408Pc_p0_0_s1 <|
    .cons tn3408Pc_p0_0_s2 <|
    .cons tn3408Pc_p0_0_s3 <|
    .cons tn3408Pc_p0_0_s4 <|
    .cons tn3408Pc_p0_0_s5 <|
    .cons tn3408Pc_p0_0_s6 <|
    .cons tn3408Pc_p0_0_s7 <|
    .cons tn3408Pc_p0_0_s8 <|
    .cons tn3408Pc_p0_0_s9 <|
    .cons tn3408Pc_p0_0_s10 <|
    .cons tn3408Pc_p0_0_s11 <|
    .cons tn3408Pc_p0_0_s12 <|
    .cons tn3408Pc_p0_0_s13 <|
    .cons tn3408Pc_p0_0_s14 <|
    .cons tn3408Pc_p0_0_s15 <|
    .cons tn3408Pc_p0_0_s16 <|
    .cons tn3408Pc_p0_0_s17 <|
    .cons tn3408Pc_p0_0_s18 <|
    .cons tn3408Pc_p0_0_s19 <|
    .cons tn3408Pc_p0_0_s20 <|
    .single

theorem tn3408Pc_p0_1_top :
    liftTop [63] 2 2 128 [9] [7] tn3408PcY1_0 tn3408PcY2_1 4 96 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s0 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 0 13 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s1 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 13 24 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s2 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 24 28 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s3 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 28 30 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s4 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 30 33 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s5 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 33 37 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s6 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 37 40 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s7 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 40 49 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s8 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 49 56 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s9 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 56 57 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s10 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 57 59 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s11 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 59 60 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s12 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 60 64 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s13 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 64 67 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s14 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 67 69 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s15 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 69 70 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s16 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 70 82 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s17 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 82 85 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s18 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 85 91 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s19 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 91 94 = true := by
  decide +kernel

theorem tn3408Pc_p0_1_s20 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_1 tn3408Lc 4 94 96 = true := by
  decide +kernel

theorem tn3408Pc_p0_1 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 128 64
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PcY1_0, tn3408PcY2_1] tn3408Lc) = true :=
  liftCheck_of_slices (d := 4)
    [13, 24, 28, 30, 33, 37, 40, 49, 56, 57, 59, 60, 64, 67, 69, 70, 82, 85, 91, 94, 96]
    tn3408Pc_p0_1_top <|
    .cons tn3408Pc_p0_1_s0 <|
    .cons tn3408Pc_p0_1_s1 <|
    .cons tn3408Pc_p0_1_s2 <|
    .cons tn3408Pc_p0_1_s3 <|
    .cons tn3408Pc_p0_1_s4 <|
    .cons tn3408Pc_p0_1_s5 <|
    .cons tn3408Pc_p0_1_s6 <|
    .cons tn3408Pc_p0_1_s7 <|
    .cons tn3408Pc_p0_1_s8 <|
    .cons tn3408Pc_p0_1_s9 <|
    .cons tn3408Pc_p0_1_s10 <|
    .cons tn3408Pc_p0_1_s11 <|
    .cons tn3408Pc_p0_1_s12 <|
    .cons tn3408Pc_p0_1_s13 <|
    .cons tn3408Pc_p0_1_s14 <|
    .cons tn3408Pc_p0_1_s15 <|
    .cons tn3408Pc_p0_1_s16 <|
    .cons tn3408Pc_p0_1_s17 <|
    .cons tn3408Pc_p0_1_s18 <|
    .cons tn3408Pc_p0_1_s19 <|
    .cons tn3408Pc_p0_1_s20 <|
    .single

theorem tn3408Pc_p0_2_top :
    liftTop [63] 2 2 128 [9] [7] tn3408PcY1_0 tn3408PcY2_2 4 81 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s0 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 0 14 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s1 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 14 19 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s2 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 19 23 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s3 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 23 25 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s4 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 25 29 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s5 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 29 38 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s6 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 38 40 = true := by
  decide +kernel

theorem tn3408Pc_p0_2_s7 :
    liftSlice [63] 2 2 128 64 [9] [7] tn3408PcY1_0 tn3408PcY2_2 tn3408Lc 4 40 44 = true := by
  decide +kernel

end SignedDifferenceSets.Tests.OddFibreTests
