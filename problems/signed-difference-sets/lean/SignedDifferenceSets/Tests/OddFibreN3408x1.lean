module

public import SignedDifferenceSets.OddFibre

/-!
# OddFibreN3408, the complete list of channels of order 2, chunk 1 of 3

Split from `OddFibreN3408` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.OddFibreTests

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

/-- N3408 (exists): the `t`-fixed channels of order 2. -/
def tn3408Lx : List (List ℕ) :=
  [[0, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 4], [0, 2, 3, 3, 1, 2, 2, 3, 2, 4, 3, 2, 1], [1, 1, 2, 1, 3,
    3, 3, 1, 3, 2, 4, 2, 4], [1, 1, 3, 1, 1, 3, 3, 3, 2, 2, 4, 2, 4], [1, 2, 2, 1, 1, 2, 2, 3, 4, 4,
    2, 2, 4], [1, 2, 2, 3, 3, 3, 2, 0, 2, 4, 3, 2, 1], [1, 2, 4, 1, 3, 2, 2, 1, 2, 4, 2, 2, 4], [2,
    0, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 4], [2, 2, 0, 3, 3, 3, 2, 2, 1, 3, 4, 2, 1], [2, 2, 1, 1, 2, 3,
    2, 4, 1, 2, 4, 2, 4], [2, 2, 1, 1, 4, 1, 2, 2, 3, 2, 4, 2, 4], [2, 2, 2, 2, 2, 0, 2, 4, 2, 2, 4,
    2, 4], [2, 2, 2, 2, 2, 2, 2, 0, 4, 4, 2, 2, 4], [2, 2, 2, 2, 4, 2, 2, 2, 0, 2, 4, 2, 4], [2, 2,
    3, 3, 2, 1, 2, 3, 0, 3, 4, 2, 1], [2, 2, 4, 2, 0, 2, 2, 2, 2, 4, 2, 2, 4], [2, 3, 3, 1, 3, 1, 1,
    3, 1, 4, 2, 2, 4], [2, 4, 2, 2, 2, 2, 0, 2, 2, 4, 2, 2, 4], [3, 1, 3, 1, 1, 2, 3, 1, 3, 2, 4, 2,
    4], [3, 2, 1, 3, 2, 0, 2, 2, 3, 3, 4, 2, 1], [3, 2, 2, 1, 1, 4, 2, 1, 2, 4, 2, 2, 4], [3, 2, 2,
    3, 0, 2, 2, 1, 3, 4, 3, 2, 1], [3, 3, 1, 1, 2, 1, 1, 3, 3, 4, 2, 2, 4], [3, 3, 1, 1, 3, 3, 1, 2,
    1, 4, 2, 2, 4], [4, 2, 0, 2, 2, 2, 2, 2, 2, 2, 4, 2, 4], [4, 2, 3, 1, 2, 1, 2, 2, 1, 2, 4, 2,
    4]]

/-- tn3408Px: the coset-sum entries on `Grp [9]` (38 nodes). -/
def tn3408PxQ1 : List (List ℕ) :=
  [[14, 14, 22]]

def tn3408PxY1_0 : List ℤ :=
  [8, 0, 0, 0, 0, 0, 0, 0, 0]

/-- tn3408Px: their vectors. -/
def tn3408PxV1 : List (List ℤ) :=
  [tn3408PxY1_0]

/-- tn3408Px: the coset-sum entries on `Grp [7]` (58 nodes). -/
def tn3408PxQ2 : List (List ℕ) :=
  [[16, 21, 23], [16, 22, 20], [18, 18, 26], [18, 22, 14], [21, 16, 23], [22, 16, 20], [22, 18, 14]]

def tn3408PxY2_0 : List ℤ :=
  [5, -2, -2, 3, -2, 3, 3]

def tn3408PxY2_1 : List ℤ :=
  [2, -2, -2, 4, -2, 4, 4]

def tn3408PxY2_2 : List ℤ :=
  [8, 0, 0, 0, 0, 0, 0]

def tn3408PxY2_3 : List ℤ :=
  [-4, 0, 0, 4, 0, 4, 4]

def tn3408PxY2_4 : List ℤ :=
  [5, 3, 3, -2, 3, -2, -2]

def tn3408PxY2_5 : List ℤ :=
  [2, 4, 4, -2, 4, -2, -2]

def tn3408PxY2_6 : List ℤ :=
  [-4, 4, 4, 0, 4, 0, 0]

/-- tn3408Px: their vectors. -/
def tn3408PxV2 : List (List ℤ) :=
  [tn3408PxY2_0, tn3408PxY2_1, tn3408PxY2_2, tn3408PxY2_3, tn3408PxY2_4, tn3408PxY2_5, tn3408PxY2_6]

theorem tn3408Px_p0_0_top :
    liftTop [63] 2 2 64 [9] [7] tn3408PxY1_0 tn3408PxY2_0 4 116 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s0 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 0 11 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s1 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 11 22 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s2 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 22 28 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s3 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 28 29 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s4 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 29 32 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s5 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 32 33 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s6 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 33 39 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s7 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 39 42 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s8 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 42 45 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s9 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 45 58 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s10 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 58 63 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s11 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 63 65 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s12 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 65 66 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s13 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 66 69 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s14 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 69 70 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s15 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 70 76 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s16 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 76 80 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s17 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 80 81 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s18 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 81 83 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s19 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 83 92 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s20 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 92 99 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s21 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 99 104 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s22 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 104 107 = true := by
  decide +kernel

theorem tn3408Px_p0_0_s23 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_0 tn3408Lx 4 107 116 = true := by
  decide +kernel

theorem tn3408Px_p0_0 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PxY1_0, tn3408PxY2_0] tn3408Lx) = true :=
  liftCheck_of_slices (d := 4)
    [11, 22, 28, 29, 32, 33, 39, 42, 45, 58, 63, 65, 66, 69, 70, 76, 80, 81, 83, 92, 99, 104, 107,
      116]
    tn3408Px_p0_0_top <|
    .cons tn3408Px_p0_0_s0 <|
    .cons tn3408Px_p0_0_s1 <|
    .cons tn3408Px_p0_0_s2 <|
    .cons tn3408Px_p0_0_s3 <|
    .cons tn3408Px_p0_0_s4 <|
    .cons tn3408Px_p0_0_s5 <|
    .cons tn3408Px_p0_0_s6 <|
    .cons tn3408Px_p0_0_s7 <|
    .cons tn3408Px_p0_0_s8 <|
    .cons tn3408Px_p0_0_s9 <|
    .cons tn3408Px_p0_0_s10 <|
    .cons tn3408Px_p0_0_s11 <|
    .cons tn3408Px_p0_0_s12 <|
    .cons tn3408Px_p0_0_s13 <|
    .cons tn3408Px_p0_0_s14 <|
    .cons tn3408Px_p0_0_s15 <|
    .cons tn3408Px_p0_0_s16 <|
    .cons tn3408Px_p0_0_s17 <|
    .cons tn3408Px_p0_0_s18 <|
    .cons tn3408Px_p0_0_s19 <|
    .cons tn3408Px_p0_0_s20 <|
    .cons tn3408Px_p0_0_s21 <|
    .cons tn3408Px_p0_0_s22 <|
    .cons tn3408Px_p0_0_s23 <|
    .single

theorem tn3408Px_p0_1_top :
    liftTop [63] 2 2 64 [9] [7] tn3408PxY1_0 tn3408PxY2_1 4 118 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s0 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 0 11 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s1 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 11 21 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s2 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 21 28 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s3 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 28 29 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s4 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 29 30 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s5 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 30 32 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s6 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 32 33 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s7 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 33 39 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s8 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 39 42 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s9 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 42 45 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s10 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 45 57 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s11 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 57 63 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s12 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 63 65 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s13 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 65 66 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s14 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 66 68 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s15 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 68 69 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s16 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 69 75 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s17 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 75 78 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s18 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 78 79 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s19 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 79 81 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s20 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 81 85 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s21 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 85 99 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s22 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 99 102 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s23 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 102 107 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s24 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 107 111 = true := by
  decide +kernel

theorem tn3408Px_p0_1_s25 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_1 tn3408Lx 4 111 118 = true := by
  decide +kernel

theorem tn3408Px_p0_1 :
    onGrp [63] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [63] [9], [9].prod),
        (LiftSearch.qIdx [63] [7], [7].prod)]
      [tn3408PxY1_0, tn3408PxY2_1] tn3408Lx) = true :=
  liftCheck_of_slices (d := 4)
    [11, 21, 28, 29, 30, 32, 33, 39, 42, 45, 57, 63, 65, 66, 68, 69, 75, 78, 79, 81, 85, 99, 102,
      107, 111, 118]
    tn3408Px_p0_1_top <|
    .cons tn3408Px_p0_1_s0 <|
    .cons tn3408Px_p0_1_s1 <|
    .cons tn3408Px_p0_1_s2 <|
    .cons tn3408Px_p0_1_s3 <|
    .cons tn3408Px_p0_1_s4 <|
    .cons tn3408Px_p0_1_s5 <|
    .cons tn3408Px_p0_1_s6 <|
    .cons tn3408Px_p0_1_s7 <|
    .cons tn3408Px_p0_1_s8 <|
    .cons tn3408Px_p0_1_s9 <|
    .cons tn3408Px_p0_1_s10 <|
    .cons tn3408Px_p0_1_s11 <|
    .cons tn3408Px_p0_1_s12 <|
    .cons tn3408Px_p0_1_s13 <|
    .cons tn3408Px_p0_1_s14 <|
    .cons tn3408Px_p0_1_s15 <|
    .cons tn3408Px_p0_1_s16 <|
    .cons tn3408Px_p0_1_s17 <|
    .cons tn3408Px_p0_1_s18 <|
    .cons tn3408Px_p0_1_s19 <|
    .cons tn3408Px_p0_1_s20 <|
    .cons tn3408Px_p0_1_s21 <|
    .cons tn3408Px_p0_1_s22 <|
    .cons tn3408Px_p0_1_s23 <|
    .cons tn3408Px_p0_1_s24 <|
    .cons tn3408Px_p0_1_s25 <|
    .single

theorem tn3408Px_p0_2_top :
    liftTop [63] 2 2 64 [9] [7] tn3408PxY1_0 tn3408PxY2_2 4 123 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s0 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 0 16 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s1 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 16 19 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s2 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 19 22 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s3 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 22 28 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s4 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 28 30 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s5 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 30 31 = true := by
  decide +kernel

theorem tn3408Px_p0_2_s6 :
    liftSlice [63] 2 2 64 0 [9] [7] tn3408PxY1_0 tn3408PxY2_2 tn3408Lx 4 31 33 = true := by
  decide +kernel

end SignedDifferenceSets.Tests.OddFibreTests
