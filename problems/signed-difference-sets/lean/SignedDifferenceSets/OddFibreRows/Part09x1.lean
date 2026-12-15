module

public import SignedDifferenceSets.OddFibre

/-!
# Part09, the complete list of channels of order 2, chunk 1 of 2

Split from `Part09` by `solver/oddfibresplit.py` (memory per module).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

/-- n19397Lx: the coset-sum entries on `Grp [1, 45]` (10926 nodes). -/
def n19397LxQ1 : List (List ℕ) :=
  [[6, 6, 6, 4, 8, 6, 10, 6], [6, 6, 6, 6, 8, 4, 10, 6]]

def n19397LxY1_0 : List ℤ :=
  [0, 0, 0, -2, 0, 0, -2, 0, 0, 2, 0, 0, -2, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0, 0, 4,
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]

def n19397LxY1_1 : List ℤ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0, -2, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0,
    0, -2, 0, 0, 2, 0, 0, -2, 0, 0, -2, 0, 0]

/-- n19397Lx: their vectors. -/
def n19397LxV1 : List (List ℤ) :=
  [n19397LxY1_0, n19397LxY1_1]

/-- n19397Lx: the coset-sum entries on `Grp [3, 9]` (73841 nodes). -/
def n19397LxQ2 : List (List ℕ) :=
  [[10, 10, 10, 10, 10, 10, 10, 18]]

def n19397LxY2_0 : List ℤ :=
  [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- n19397Lx: their vectors. -/
def n19397LxV2 : List (List ℤ) :=
  [n19397LxY2_0]

theorem n19397Lx_q1_top :
    quotTop [1, 45] (2 * 3) (64 + 0 * ((3 : ℤ) - 1)) 64 2 8 2 12 = true := by
  decide +kernel

theorem n19397Lx_q1_s0 :
    quotSlice [1, 45] (2 * 3) (64 + 0 * ((3 : ℤ) - 1)) (0 * 3) 64 2 8 n19397LxQ1 2 0 4 = true := by
  decide +kernel

theorem n19397Lx_q1_s1 :
    quotSlice [1, 45] (2 * 3) (64 + 0 * ((3 : ℤ) - 1)) (0 * 3) 64 2 8 n19397LxQ1 2 4 5 = true := by
  decide +kernel

theorem n19397Lx_q1_s2 :
    quotSlice [1, 45] (2 * 3) (64 + 0 * ((3 : ℤ) - 1)) (0 * 3) 64 2 8 n19397LxQ1 2 5 8 = true := by
  decide +kernel

theorem n19397Lx_q1_s3 :
    quotSlice [1, 45] (2 * 3) (64 + 0 * ((3 : ℤ) - 1)) (0 * 3) 64 2 8 n19397LxQ1 2 8 12 = true := by
  decide +kernel

theorem n19397Lx_q1 :
    onGrp [1, 45] (fun v add => quotListCheck v add (2 * 3) (64 + 0 * ((3 : ℤ) - 1)) (0 * 3) 64 2 8
      n19397LxQ1) = true :=
  quotList_of_slices (d := 2)
    [4, 5, 8, 12]
    n19397Lx_q1_top <|
    .cons n19397Lx_q1_s0 <|
    .cons n19397Lx_q1_s1 <|
    .cons n19397Lx_q1_s2 <|
    .cons n19397Lx_q1_s3 <|
    .single

theorem n19397Lx_q2_top :
    quotTop [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) 64 2 8 3 77 = true := by
  decide +kernel

theorem n19397Lx_q2_s0 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 0 9 = true := by
  decide +kernel

theorem n19397Lx_q2_s1 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 9 12 = true := by
  decide +kernel

theorem n19397Lx_q2_s2 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 12 13 = true := by
  decide +kernel

theorem n19397Lx_q2_s3 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 13 16 = true := by
  decide +kernel

theorem n19397Lx_q2_s4 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 16 17 = true := by
  decide +kernel

theorem n19397Lx_q2_s5 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 17 19 = true := by
  decide +kernel

theorem n19397Lx_q2_s6 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 19 24 = true := by
  decide +kernel

theorem n19397Lx_q2_s7 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 24 27 = true := by
  decide +kernel

theorem n19397Lx_q2_s8 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 27 28 = true := by
  decide +kernel

theorem n19397Lx_q2_s9 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 28 31 = true := by
  decide +kernel

theorem n19397Lx_q2_s10 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 31 32 = true := by
  decide +kernel

theorem n19397Lx_q2_s11 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 32 33 = true := by
  decide +kernel

theorem n19397Lx_q2_s12 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 33 35 = true := by
  decide +kernel

theorem n19397Lx_q2_s13 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 35 36 = true := by
  decide +kernel

theorem n19397Lx_q2_s14 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 36 37 = true := by
  decide +kernel

theorem n19397Lx_q2_s15 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 37 40 = true := by
  decide +kernel

theorem n19397Lx_q2_s16 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 40 42 = true := by
  decide +kernel

theorem n19397Lx_q2_s17 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 42 48 = true := by
  decide +kernel

theorem n19397Lx_q2_s18 :
    quotSlice [3, 9] (2 * 5) (64 + 0 * ((5 : ℤ) - 1)) (0 * 5) 64 2 8 n19397LxQ2 3 48 49 = true := by
  decide +kernel

end SignedDifferenceSets.OddFibreRows
