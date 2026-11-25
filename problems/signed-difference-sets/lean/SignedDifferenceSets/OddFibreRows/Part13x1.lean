module

public import SignedDifferenceSets.OddFibre

/-!
# Part13, the complete list of channels of order 2, chunk 1 of 4

Split from `Part13` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

/-- N39201: the `t`-fixed channels of order 2 (sum `r = 8`). -/
def n39201Lx : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 4, 2, 2, 2, 4, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 0, 2, 3, 3,
    1, 2, 2, 3, 2, 4, 3, 2, 1], [2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 3, 3, 3, 1, 3, 2, 4, 2, 4], [2, 2,
    2, 2, 2, 2, 2, 1, 1, 3, 1, 1, 3, 3, 3, 2, 2, 4, 2, 4], [2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 2,
    2, 3, 4, 4, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 3, 3, 3, 2, 0, 2, 4, 3, 2, 1], [2, 2, 2, 2,
    2, 2, 2, 1, 2, 4, 1, 3, 2, 2, 1, 2, 4, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 4, 2,
    2, 2, 4, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 3, 3, 3, 2, 2, 1, 3, 4, 2, 1], [2, 2, 2, 2, 2, 2,
    2, 2, 2, 1, 1, 2, 3, 2, 4, 1, 2, 4, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 4, 1, 2, 2, 3, 2,
    4, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 4, 2, 2, 4, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 0, 4, 4, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 0, 2, 4, 2,
    4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 1, 2, 3, 0, 3, 4, 2, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2, 4,
    2, 0, 2, 2, 2, 2, 4, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1, 3, 1, 1, 3, 1, 4, 2, 2, 4], [2,
    2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 0, 2, 2, 4, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 3, 1, 3, 1, 1,
    2, 3, 1, 3, 2, 4, 2, 4], [2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 3, 2, 0, 2, 2, 3, 3, 4, 2, 1], [2, 2, 2,
    2, 2, 2, 2, 3, 2, 2, 1, 1, 4, 2, 1, 2, 4, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 0, 2, 2,
    1, 3, 4, 3, 2, 1], [2, 2, 2, 2, 2, 2, 2, 3, 3, 1, 1, 2, 1, 1, 3, 3, 4, 2, 2, 4], [2, 2, 2, 2, 2,
    2, 2, 3, 3, 1, 1, 3, 3, 1, 2, 1, 4, 2, 2, 4], [2, 2, 2, 2, 2, 2, 2, 4, 2, 0, 2, 2, 2, 2, 2, 2,
    2, 4, 2, 4], [2, 2, 2, 2, 2, 2, 2, 4, 2, 3, 1, 2, 1, 2, 2, 1, 2, 4, 2, 4]]

/-- n39201Px: the coset-sum entries on `Grp [27]` (67 nodes). -/
def n39201PxQ1 : List (List ℕ) :=
  [[14, 14, 14, 22]]

def n39201PxY1_0 : List ℤ :=
  [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- n39201Px: their vectors. -/
def n39201PxV1 : List (List ℤ) :=
  [n39201PxY1_0]

/-- n39201Px: the coset-sum entries on `Grp [7]` (58 nodes). -/
def n39201PxQ2 : List (List ℕ) :=
  [[52, 57, 59], [52, 58, 56], [54, 54, 62], [54, 58, 50], [57, 52, 59], [58, 52, 56], [58, 54, 50]]

def n39201PxY2_0 : List ℤ :=
  [5, -2, -2, 3, -2, 3, 3]

def n39201PxY2_1 : List ℤ :=
  [2, -2, -2, 4, -2, 4, 4]

def n39201PxY2_2 : List ℤ :=
  [8, 0, 0, 0, 0, 0, 0]

def n39201PxY2_3 : List ℤ :=
  [-4, 0, 0, 4, 0, 4, 4]

def n39201PxY2_4 : List ℤ :=
  [5, 3, 3, -2, 3, -2, -2]

def n39201PxY2_5 : List ℤ :=
  [2, 4, 4, -2, 4, -2, -2]

def n39201PxY2_6 : List ℤ :=
  [-4, 4, 4, 0, 4, 0, 0]

/-- n39201Px: their vectors. -/
def n39201PxV2 : List (List ℤ) :=
  [n39201PxY2_0, n39201PxY2_1, n39201PxY2_2, n39201PxY2_3, n39201PxY2_4, n39201PxY2_5, n39201PxY2_6]

theorem n39201Px_p0_0_top :
    liftTop [189] 2 2 64 [27] [7] n39201PxY1_0 n39201PxY2_0 11 290 = true := by
  decide +kernel

theorem n39201Px_p0_0_s0 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 0 44 = true := by
  decide +kernel

theorem n39201Px_p0_0_s1 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 44 84 = true := by
  decide +kernel

theorem n39201Px_p0_0_s2 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 84 107 = true := by
  decide +kernel

theorem n39201Px_p0_0_s3 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 107 113 = true := by
  decide +kernel

theorem n39201Px_p0_0_s4 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 113 115 = true := by
  decide +kernel

theorem n39201Px_p0_0_s5 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 115 119 = true := by
  decide +kernel

theorem n39201Px_p0_0_s6 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 119 134 = true := by
  decide +kernel

theorem n39201Px_p0_0_s7 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 134 138 = true := by
  decide +kernel

theorem n39201Px_p0_0_s8 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 138 141 = true := by
  decide +kernel

theorem n39201Px_p0_0_s9 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 141 147 = true := by
  decide +kernel

theorem n39201Px_p0_0_s10 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 147 148 = true := by
  decide +kernel

theorem n39201Px_p0_0_s11 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 148 151 = true := by
  decide +kernel

theorem n39201Px_p0_0_s12 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 151 152 = true := by
  decide +kernel

theorem n39201Px_p0_0_s13 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 152 155 = true := by
  decide +kernel

theorem n39201Px_p0_0_s14 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 155 163 = true := by
  decide +kernel

theorem n39201Px_p0_0_s15 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 163 176 = true := by
  decide +kernel

theorem n39201Px_p0_0_s16 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 176 180 = true := by
  decide +kernel

theorem n39201Px_p0_0_s17 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 180 185 = true := by
  decide +kernel

theorem n39201Px_p0_0_s18 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 185 186 = true := by
  decide +kernel

theorem n39201Px_p0_0_s19 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 186 189 = true := by
  decide +kernel

theorem n39201Px_p0_0_s20 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 189 190 = true := by
  decide +kernel

theorem n39201Px_p0_0_s21 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 190 196 = true := by
  decide +kernel

theorem n39201Px_p0_0_s22 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 196 207 = true := by
  decide +kernel

theorem n39201Px_p0_0_s23 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 207 228 = true := by
  decide +kernel

theorem n39201Px_p0_0_s24 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 228 267 = true := by
  decide +kernel

theorem n39201Px_p0_0_s25 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_0 n39201Lx 11 267 290 = true := by
  decide +kernel

theorem n39201Px_p0_0 :
    onGrp [189] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [189] [27], [27].prod),
        (LiftSearch.qIdx [189] [7], [7].prod)]
      [n39201PxY1_0, n39201PxY2_0] n39201Lx) = true :=
  liftCheck_of_slices (d := 11)
    [44, 84, 107, 113, 115, 119, 134, 138, 141, 147, 148, 151, 152, 155, 163, 176, 180, 185, 186,
      189, 190, 196, 207, 228, 267, 290]
    n39201Px_p0_0_top <|
    .cons n39201Px_p0_0_s0 <|
    .cons n39201Px_p0_0_s1 <|
    .cons n39201Px_p0_0_s2 <|
    .cons n39201Px_p0_0_s3 <|
    .cons n39201Px_p0_0_s4 <|
    .cons n39201Px_p0_0_s5 <|
    .cons n39201Px_p0_0_s6 <|
    .cons n39201Px_p0_0_s7 <|
    .cons n39201Px_p0_0_s8 <|
    .cons n39201Px_p0_0_s9 <|
    .cons n39201Px_p0_0_s10 <|
    .cons n39201Px_p0_0_s11 <|
    .cons n39201Px_p0_0_s12 <|
    .cons n39201Px_p0_0_s13 <|
    .cons n39201Px_p0_0_s14 <|
    .cons n39201Px_p0_0_s15 <|
    .cons n39201Px_p0_0_s16 <|
    .cons n39201Px_p0_0_s17 <|
    .cons n39201Px_p0_0_s18 <|
    .cons n39201Px_p0_0_s19 <|
    .cons n39201Px_p0_0_s20 <|
    .cons n39201Px_p0_0_s21 <|
    .cons n39201Px_p0_0_s22 <|
    .cons n39201Px_p0_0_s23 <|
    .cons n39201Px_p0_0_s24 <|
    .cons n39201Px_p0_0_s25 <|
    .single

theorem n39201Px_p0_1_top :
    liftTop [189] 2 2 64 [27] [7] n39201PxY1_0 n39201PxY2_1 11 294 = true := by
  decide +kernel

theorem n39201Px_p0_1_s0 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 0 20 = true := by
  decide +kernel

theorem n39201Px_p0_1_s1 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 20 43 = true := by
  decide +kernel

theorem n39201Px_p0_1_s2 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 43 65 = true := by
  decide +kernel

theorem n39201Px_p0_1_s3 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 65 86 = true := by
  decide +kernel

theorem n39201Px_p0_1_s4 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 86 105 = true := by
  decide +kernel

theorem n39201Px_p0_1_s5 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 105 112 = true := by
  decide +kernel

theorem n39201Px_p0_1_s6 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 112 115 = true := by
  decide +kernel

theorem n39201Px_p0_1_s7 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 115 121 = true := by
  decide +kernel

theorem n39201Px_p0_1_s8 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 121 133 = true := by
  decide +kernel

theorem n39201Px_p0_1_s9 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 133 135 = true := by
  decide +kernel

theorem n39201Px_p0_1_s10 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 135 136 = true := by
  decide +kernel

theorem n39201Px_p0_1_s11 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 136 138 = true := by
  decide +kernel

theorem n39201Px_p0_1_s12 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 138 144 = true := by
  decide +kernel

theorem n39201Px_p0_1_s13 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 144 146 = true := by
  decide +kernel

theorem n39201Px_p0_1_s14 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 146 147 = true := by
  decide +kernel

theorem n39201Px_p0_1_s15 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 147 149 = true := by
  decide +kernel

theorem n39201Px_p0_1_s16 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 149 150 = true := by
  decide +kernel

theorem n39201Px_p0_1_s17 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 150 153 = true := by
  decide +kernel

theorem n39201Px_p0_1_s18 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 153 161 = true := by
  decide +kernel

theorem n39201Px_p0_1_s19 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 161 174 = true := by
  decide +kernel

theorem n39201Px_p0_1_s20 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 174 177 = true := by
  decide +kernel

theorem n39201Px_p0_1_s21 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 177 180 = true := by
  decide +kernel

theorem n39201Px_p0_1_s22 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 180 186 = true := by
  decide +kernel

theorem n39201Px_p0_1_s23 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 186 187 = true := by
  decide +kernel

theorem n39201Px_p0_1_s24 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 187 189 = true := by
  decide +kernel

theorem n39201Px_p0_1_s25 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 189 190 = true := by
  decide +kernel

theorem n39201Px_p0_1_s26 :
    liftSlice [189] 2 2 64 0 [27] [7] n39201PxY1_0 n39201PxY2_1 n39201Lx 11 190 197 = true := by
  decide +kernel

end SignedDifferenceSets.OddFibreRows
