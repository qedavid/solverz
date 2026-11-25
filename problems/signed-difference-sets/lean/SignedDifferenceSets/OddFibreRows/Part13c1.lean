module

public import SignedDifferenceSets.OddFibre

/-!
# Part13, the complete list of contractions, chunk 1 of 4

Split from `Part13` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

/-- N39201: the `t`-fixed contractions (sum `s = 62`). -/
def n39201Lc : List (List ℕ) :=
  []

/-- n39201Pc: the coset-sum entries on `Grp [27]` (67 nodes). -/
def n39201PcQ1 : List (List ℕ) :=
  [[16, 16, 16, 24]]

def n39201PcY1_0 : List ℤ :=
  [10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]

/-- n39201Pc: their vectors. -/
def n39201PcV1 : List (List ℤ) :=
  [n39201PcY1_0]

/-- n39201Pc: the coset-sum entries on `Grp [7]` (58 nodes). -/
def n39201PcQ2 : List (List ℕ) :=
  [[60, 64, 68], [60, 66, 62], [61, 66, 59], [64, 60, 68], [64, 64, 56], [66, 60, 62], [66, 61, 59]]

def n39201PcY2_0 : List ℤ :=
  [14, 6, 6, 10, 6, 10, 10]

def n39201PcY2_1 : List ℤ :=
  [8, 6, 6, 12, 6, 12, 12]

def n39201PcY2_2 : List ℤ :=
  [5, 7, 7, 12, 7, 12, 12]

def n39201PcY2_3 : List ℤ :=
  [14, 10, 10, 6, 10, 6, 6]

def n39201PcY2_4 : List ℤ :=
  [2, 10, 10, 10, 10, 10, 10]

def n39201PcY2_5 : List ℤ :=
  [8, 12, 12, 6, 12, 6, 6]

def n39201PcY2_6 : List ℤ :=
  [5, 12, 12, 7, 12, 7, 7]

/-- n39201Pc: their vectors. -/
def n39201PcV2 : List (List ℤ) :=
  [n39201PcY2_0, n39201PcY2_1, n39201PcY2_2, n39201PcY2_3, n39201PcY2_4, n39201PcY2_5, n39201PcY2_6]

theorem n39201Pc_p0_0_top :
    liftTop [189] 2 2 84 [27] [7] n39201PcY1_0 n39201PcY2_0 8 63 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s0 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 0 11 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s1 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 11 19 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s2 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 19 20 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s3 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 20 26 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s4 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 26 27 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s5 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 27 35 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s6 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 35 45 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s7 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 45 46 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s8 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 46 50 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s9 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 50 61 = true := by
  decide +kernel

theorem n39201Pc_p0_0_s10 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_0 n39201Lc 8 61 63 = true := by
  decide +kernel

theorem n39201Pc_p0_0 :
    onGrp [189] (fun v add => liftListCheck v add 2 2 84 20
      [(LiftSearch.qIdx [189] [27], [27].prod),
        (LiftSearch.qIdx [189] [7], [7].prod)]
      [n39201PcY1_0, n39201PcY2_0] n39201Lc) = true :=
  liftCheck_of_slices (d := 8)
    [11, 19, 20, 26, 27, 35, 45, 46, 50, 61, 63]
    n39201Pc_p0_0_top <|
    .cons n39201Pc_p0_0_s0 <|
    .cons n39201Pc_p0_0_s1 <|
    .cons n39201Pc_p0_0_s2 <|
    .cons n39201Pc_p0_0_s3 <|
    .cons n39201Pc_p0_0_s4 <|
    .cons n39201Pc_p0_0_s5 <|
    .cons n39201Pc_p0_0_s6 <|
    .cons n39201Pc_p0_0_s7 <|
    .cons n39201Pc_p0_0_s8 <|
    .cons n39201Pc_p0_0_s9 <|
    .cons n39201Pc_p0_0_s10 <|
    .single

theorem n39201Pc_p0_1_top :
    liftTop [189] 2 2 84 [27] [7] n39201PcY1_0 n39201PcY2_1 8 51 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s0 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 0 2 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s1 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 2 4 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s2 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 4 5 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s3 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 5 6 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s4 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 6 9 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s5 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 9 12 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s6 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 12 13 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s7 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 13 16 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s8 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 16 17 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s9 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 17 22 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s10 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 22 24 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s11 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 24 25 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s12 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 25 28 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s13 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 28 30 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s14 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 30 31 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s15 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 31 32 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s16 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 32 35 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s17 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 35 40 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s18 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 40 41 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s19 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 41 44 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s20 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 44 45 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s21 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 45 48 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s22 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 48 49 = true := by
  decide +kernel

theorem n39201Pc_p0_1_s23 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_1 n39201Lc 8 49 51 = true := by
  decide +kernel

theorem n39201Pc_p0_1 :
    onGrp [189] (fun v add => liftListCheck v add 2 2 84 20
      [(LiftSearch.qIdx [189] [27], [27].prod),
        (LiftSearch.qIdx [189] [7], [7].prod)]
      [n39201PcY1_0, n39201PcY2_1] n39201Lc) = true :=
  liftCheck_of_slices (d := 8)
    [2, 4, 5, 6, 9, 12, 13, 16, 17, 22, 24, 25, 28, 30, 31, 32, 35, 40, 41, 44, 45, 48, 49, 51]
    n39201Pc_p0_1_top <|
    .cons n39201Pc_p0_1_s0 <|
    .cons n39201Pc_p0_1_s1 <|
    .cons n39201Pc_p0_1_s2 <|
    .cons n39201Pc_p0_1_s3 <|
    .cons n39201Pc_p0_1_s4 <|
    .cons n39201Pc_p0_1_s5 <|
    .cons n39201Pc_p0_1_s6 <|
    .cons n39201Pc_p0_1_s7 <|
    .cons n39201Pc_p0_1_s8 <|
    .cons n39201Pc_p0_1_s9 <|
    .cons n39201Pc_p0_1_s10 <|
    .cons n39201Pc_p0_1_s11 <|
    .cons n39201Pc_p0_1_s12 <|
    .cons n39201Pc_p0_1_s13 <|
    .cons n39201Pc_p0_1_s14 <|
    .cons n39201Pc_p0_1_s15 <|
    .cons n39201Pc_p0_1_s16 <|
    .cons n39201Pc_p0_1_s17 <|
    .cons n39201Pc_p0_1_s18 <|
    .cons n39201Pc_p0_1_s19 <|
    .cons n39201Pc_p0_1_s20 <|
    .cons n39201Pc_p0_1_s21 <|
    .cons n39201Pc_p0_1_s22 <|
    .cons n39201Pc_p0_1_s23 <|
    .single

theorem n39201Pc_p0_2_top :
    liftTop [189] 2 2 84 [27] [7] n39201PcY1_0 n39201PcY2_2 10 237 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s0 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 0 6 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s1 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 6 9 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s2 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 9 14 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s3 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 14 17 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s4 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 17 27 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s5 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 27 34 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s6 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 34 43 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s7 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 43 46 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s8 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 46 51 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s9 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 51 54 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s10 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 54 64 = true := by
  decide +kernel

theorem n39201Pc_p0_2_s11 :
    liftSlice [189] 2 2 84 20 [27] [7] n39201PcY1_0 n39201PcY2_2 n39201Lc 10 64 67 = true := by
  decide +kernel

end SignedDifferenceSets.OddFibreRows
