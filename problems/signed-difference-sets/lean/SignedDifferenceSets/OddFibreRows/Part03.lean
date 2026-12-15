module

public import SignedDifferenceSets.OddFibre

/-!
# Rows with U = C₂ closed by lifted lists, part 03

2 rows (N68010, N25155): no channel of order 2 (`not_hasSDS_of_noTwistRow`) (R93, Angle 1; generated
by `solver/oddfibrerows.py`).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

/-- n68010Lx: the coset-sum entries on `Grp [49]` (532 nodes). -/
def n68010LxQ1 : List (List ℕ) :=
  [[10, 10, 7, 16, 13], [10, 10, 10, 16, 4], [10, 10, 16, 7, 13], [10, 10, 16, 10, 4]]

def n68010LxY1_0 : List ℤ :=
  [3, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, -3, 0, 0,
    0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0]

def n68010LxY1_1 : List ℤ :=
  [-6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0]

def n68010LxY1_2 : List ℤ :=
  [3, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0,
    0, 0, 0, -3, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0]

def n68010LxY1_3 : List ℤ :=
  [-6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- n68010Lx: their vectors. -/
def n68010LxV1 : List (List ℤ) :=
  [n68010LxY1_0, n68010LxY1_1, n68010LxY1_2, n68010LxY1_3]

/-- n68010Lx: the coset-sum entries on `Grp [5]` (179 nodes). -/
def n68010LxQ2 : List (List ℕ) :=
  [[98, 98, 110]]

def n68010LxY2_0 : List ℤ :=
  [12, 0, 0, 0, 0]

/-- n68010Lx: their vectors. -/
def n68010LxV2 : List (List ℤ) :=
  [n68010LxY2_0]

theorem n68010Lx_p0_0 :
    onGrp [245] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [245] [49], [49].prod),
        (LiftSearch.qIdx [245] [5], [5].prod)]
      [n68010LxY1_0, n68010LxY2_0] []) = true := by
  decide +kernel

theorem n68010Lx_p1_0 :
    onGrp [245] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [245] [49], [49].prod),
        (LiftSearch.qIdx [245] [5], [5].prod)]
      [n68010LxY1_1, n68010LxY2_0] []) = true := by
  decide +kernel

theorem n68010Lx_p2_0 :
    onGrp [245] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [245] [49], [49].prod),
        (LiftSearch.qIdx [245] [5], [5].prod)]
      [n68010LxY1_2, n68010LxY2_0] []) = true := by
  decide +kernel

theorem n68010Lx_p3_0 :
    onGrp [245] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [245] [49], [49].prod),
        (LiftSearch.qIdx [245] [5], [5].prod)]
      [n68010LxY1_3, n68010LxY2_0] []) = true := by
  decide +kernel

/-- n68010Lx: the lifted search, 945 nodes, 4725 tries. -/
theorem n68010Lx_complete :
    @ListComplete (Grp [245]) _ (Grp.fintype [245] (by decide)) (Grp.indexed [245] (by decide))
      2 144 0 144 4 12 [] :=
  listComplete_grp (q₁ := [49]) (q₂ := [5]) (c₁ := 5) (c₂ := 49)
    (L₁ := n68010LxQ1) (L₂ := n68010LxQ2) (V₁ := n68010LxV1) (V₂ := n68010LxV2) _
    (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n68010Lx_p0_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n68010Lx_p1_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n68010Lx_p2_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n68010Lx_p3_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    onGrp_liftAll_nil (by decide)))))

/-- N68010 SDS(490,232,88,[490]): no channel of order 2 on `Grp [245]`
fixed by `x ↦ 4x`. -/
theorem n68010_not_hasSDS : ¬ HasSDS (ZMod 490) 232 88 :=
  not_hasSDS_of_noTwistRow (ms := [490]) (ds := [245]) (as := [1])
    (us := [245]) (k := 232) (n := 144) (t := 4) (r := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) n68010Lx_complete _

/-- n25155Lx: the coset-sum entries on `Grp [1, 51]` (5651 nodes). -/
def n25155LxQ1 : List (List ℕ) :=
  [[5, 6, 7, 7, 5, 6, 10, 6], [5, 7, 5, 6, 6, 7, 10, 6], [6, 6, 5, 7, 7, 5, 10, 6], [7, 7, 6, 6, 5,
    5, 10, 6]]

def n25155LxY1_0 : List ℤ :=
  [0, -1, -1, 0, -1, 1, 0, 1, -1, 1, 1, -1, 0, -1, 1, 1, -1, 4, 1, 0, 1, 1, -1, -1, 0, 0, -1, 0, 1,
    1, 1, -1, -1, 1, 4, 0, 1, -1, 0, 0, 1, -1, 1, 0, -1, 0, -1, 0, 0, 0, 0]

def n25155LxY1_1 : List ℤ :=
  [0, -1, -1, 1, -1, -1, 1, -1, -1, 0, -1, 0, 1, -1, -1, 0, -1, 4, 0, 1, -1, 0, 0, 0, 1, 1, -1, 1,
    -1, -1, 0, 0, -1, 0, 4, 1, 0, 0, 1, 1, -1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1]

def n25155LxY1_2 : List ℤ :=
  [0, 0, 0, 0, 0, -1, 0, -1, 0, 1, -1, 1, 0, 0, -1, 1, 0, 4, 1, -1, -1, 1, 1, 1, 0, -1, 0, 0, -1,
    -1, 1, 1, 0, 1, 4, -1, 1, 1, -1, 0, -1, 1, 1, -1, 1, 0, 1, -1, 0, -1, -1]

def n25155LxY1_3 : List ℤ :=
  [0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, -1, 1, 1, 0, 0, 1, 4, 0, -1, 0, 0, -1, -1, 1, -1, 1, 1, 0, 0, 0,
    -1, 1, 0, 4, -1, 0, -1, -1, 1, 0, -1, 0, -1, -1, 1, -1, -1, 1, -1, -1]

/-- n25155Lx: their vectors. -/
def n25155LxV1 : List (List ℤ) :=
  [n25155LxY1_0, n25155LxY1_1, n25155LxY1_2, n25155LxY1_3]

/-- n25155Lx: the coset-sum entries on `Grp [3, 3]` (3109 nodes). -/
def n25155LxQ2 : List (List ℕ) :=
  [[34, 34, 34, 34, 42]]

def n25155LxY2_0 : List ℤ :=
  [8, 0, 0, 0, 0, 0, 0, 0, 0]

/-- n25155Lx: their vectors. -/
def n25155LxV2 : List (List ℤ) :=
  [n25155LxY2_0]

theorem n25155Lx_p0_0_top :
    liftTop [3, 51] 2 2 64 [1, 51] [3, 3] n25155LxY1_0 n25155LxY2_0 6 33 = true := by
  decide +kernel

theorem n25155Lx_p0_0_s0 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_0 n25155LxY2_0 [] 6 0 9 = true := by
  decide +kernel

theorem n25155Lx_p0_0_s1 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_0 n25155LxY2_0 [] 6 9 18 = true := by
  decide +kernel

theorem n25155Lx_p0_0_s2 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_0 n25155LxY2_0 [] 6 18 20 = true := by
  decide +kernel

theorem n25155Lx_p0_0_s3 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_0 n25155LxY2_0 [] 6 20 27 = true := by
  decide +kernel

theorem n25155Lx_p0_0_s4 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_0 n25155LxY2_0 [] 6 27 33 = true := by
  decide +kernel

theorem n25155Lx_p0_0 :
    onGrp [3, 51] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [3, 51] [1, 51], [1, 51].prod),
        (LiftSearch.qIdx [3, 51] [3, 3], [3, 3].prod)]
      [n25155LxY1_0, n25155LxY2_0] []) = true :=
  liftCheck_of_slices (d := 6)
    [9, 18, 20, 27, 33]
    n25155Lx_p0_0_top <|
    .cons n25155Lx_p0_0_s0 <|
    .cons n25155Lx_p0_0_s1 <|
    .cons n25155Lx_p0_0_s2 <|
    .cons n25155Lx_p0_0_s3 <|
    .cons n25155Lx_p0_0_s4 <|
    .single

theorem n25155Lx_p1_0_top :
    liftTop [3, 51] 2 2 64 [1, 51] [3, 3] n25155LxY1_1 n25155LxY2_0 5 20 = true := by
  decide +kernel

theorem n25155Lx_p1_0_s0 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_1 n25155LxY2_0 [] 5 0 5 = true := by
  decide +kernel

theorem n25155Lx_p1_0_s1 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_1 n25155LxY2_0 [] 5 5 8 = true := by
  decide +kernel

theorem n25155Lx_p1_0_s2 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_1 n25155LxY2_0 [] 5 8 12 = true := by
  decide +kernel

theorem n25155Lx_p1_0_s3 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_1 n25155LxY2_0 [] 5 12 15 = true := by
  decide +kernel

theorem n25155Lx_p1_0_s4 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_1 n25155LxY2_0 [] 5 15 20 = true := by
  decide +kernel

theorem n25155Lx_p1_0 :
    onGrp [3, 51] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [3, 51] [1, 51], [1, 51].prod),
        (LiftSearch.qIdx [3, 51] [3, 3], [3, 3].prod)]
      [n25155LxY1_1, n25155LxY2_0] []) = true :=
  liftCheck_of_slices (d := 5)
    [5, 8, 12, 15, 20]
    n25155Lx_p1_0_top <|
    .cons n25155Lx_p1_0_s0 <|
    .cons n25155Lx_p1_0_s1 <|
    .cons n25155Lx_p1_0_s2 <|
    .cons n25155Lx_p1_0_s3 <|
    .cons n25155Lx_p1_0_s4 <|
    .single

theorem n25155Lx_p2_0_top :
    liftTop [3, 51] 2 2 64 [1, 51] [3, 3] n25155LxY1_2 n25155LxY2_0 5 21 = true := by
  decide +kernel

theorem n25155Lx_p2_0_s0 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_2 n25155LxY2_0 [] 5 0 6 = true := by
  decide +kernel

theorem n25155Lx_p2_0_s1 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_2 n25155LxY2_0 [] 5 6 9 = true := by
  decide +kernel

theorem n25155Lx_p2_0_s2 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_2 n25155LxY2_0 [] 5 9 10 = true := by
  decide +kernel

theorem n25155Lx_p2_0_s3 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_2 n25155LxY2_0 [] 5 10 15 = true := by
  decide +kernel

theorem n25155Lx_p2_0_s4 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_2 n25155LxY2_0 [] 5 15 19 = true := by
  decide +kernel

theorem n25155Lx_p2_0_s5 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_2 n25155LxY2_0 [] 5 19 21 = true := by
  decide +kernel

theorem n25155Lx_p2_0 :
    onGrp [3, 51] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [3, 51] [1, 51], [1, 51].prod),
        (LiftSearch.qIdx [3, 51] [3, 3], [3, 3].prod)]
      [n25155LxY1_2, n25155LxY2_0] []) = true :=
  liftCheck_of_slices (d := 5)
    [6, 9, 10, 15, 19, 21]
    n25155Lx_p2_0_top <|
    .cons n25155Lx_p2_0_s0 <|
    .cons n25155Lx_p2_0_s1 <|
    .cons n25155Lx_p2_0_s2 <|
    .cons n25155Lx_p2_0_s3 <|
    .cons n25155Lx_p2_0_s4 <|
    .cons n25155Lx_p2_0_s5 <|
    .single

theorem n25155Lx_p3_0_top :
    liftTop [3, 51] 2 2 64 [1, 51] [3, 3] n25155LxY1_3 n25155LxY2_0 6 33 = true := by
  decide +kernel

theorem n25155Lx_p3_0_s0 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_3 n25155LxY2_0 [] 6 0 9 = true := by
  decide +kernel

theorem n25155Lx_p3_0_s1 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_3 n25155LxY2_0 [] 6 9 12 = true := by
  decide +kernel

theorem n25155Lx_p3_0_s2 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_3 n25155LxY2_0 [] 6 12 22 = true := by
  decide +kernel

theorem n25155Lx_p3_0_s3 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_3 n25155LxY2_0 [] 6 22 27 = true := by
  decide +kernel

theorem n25155Lx_p3_0_s4 :
    liftSlice [3, 51] 2 2 64 0 [1, 51] [3, 3] n25155LxY1_3 n25155LxY2_0 [] 6 27 33 = true := by
  decide +kernel

theorem n25155Lx_p3_0 :
    onGrp [3, 51] (fun v add => liftListCheck v add 2 2 64 0
      [(LiftSearch.qIdx [3, 51] [1, 51], [1, 51].prod),
        (LiftSearch.qIdx [3, 51] [3, 3], [3, 3].prod)]
      [n25155LxY1_3, n25155LxY2_0] []) = true :=
  liftCheck_of_slices (d := 6)
    [9, 12, 22, 27, 33]
    n25155Lx_p3_0_top <|
    .cons n25155Lx_p3_0_s0 <|
    .cons n25155Lx_p3_0_s1 <|
    .cons n25155Lx_p3_0_s2 <|
    .cons n25155Lx_p3_0_s3 <|
    .cons n25155Lx_p3_0_s4 <|
    .single

/-- n25155Lx: the lifted search, 4410 nodes, 22050 tries. -/
theorem n25155Lx_complete :
    @ListComplete (Grp [3, 51]) _
      (Grp.fintype [3, 51] (by decide)) (Grp.indexed [3, 51] (by decide))
      2 64 0 64 2 8 [] :=
  listComplete_grp (q₁ := [1, 51]) (q₂ := [3, 3]) (c₁ := 3) (c₂ := 17)
    (L₁ := n25155LxQ1) (L₂ := n25155LxQ2) (V₁ := n25155LxV1) (V₂ := n25155LxV2) _
    (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n25155Lx_p0_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n25155Lx_p1_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n25155Lx_p2_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n25155Lx_p3_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    onGrp_liftAll_nil (by decide)))))

/-- N25155 SDS(306,66,2,[3, 102]): no channel of order 2 on `Grp [3, 51]`
fixed by `x ↦ 2x`. -/
theorem n25155_not_hasSDS : ¬ HasSDS (ZMod 3 × ZMod 102) 66 2 :=
  not_hasSDS_of_noTwistRow (ms := [3, 102]) (ds := [3, 51]) (as := [0, 1])
    (us := [0, 51]) (k := 66) (n := 64) (t := 2) (r := 8)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) n25155Lx_complete _

end SignedDifferenceSets.OddFibreRows
