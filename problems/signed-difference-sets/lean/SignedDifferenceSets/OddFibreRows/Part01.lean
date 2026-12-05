module

public import SignedDifferenceSets.OddFibre

/-!
# Rows with U = C₂ closed by lifted lists, part 01

2 rows (N38174, N33150): no channel of order 2 (`not_hasSDS_of_noTwistRow`) (R93, Angle 1; generated
by `solver/oddfibrerows.py`).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

/-- n38174Lx: the coset-sum entries on `Grp [17]` (1675 nodes). -/
def n38174LxQ1 : List (List ℕ) :=
  [[22, 22, 22, 22, 32]]

def n38174LxY1_0 : List ℤ :=
  [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- n38174Lx: their vectors. -/
def n38174LxV1 : List (List ℤ) :=
  [n38174LxY1_0]

/-- n38174Lx: the coset-sum entries on `Grp [11]` (44 nodes). -/
def n38174LxQ2 : List (List ℕ) :=
  [[32, 38, 34], [34, 34, 44], [38, 32, 34]]

def n38174LxY2_0 : List ℤ :=
  [0, -2, 4, -2, -2, -2, 4, 4, 4, -2, 4]

def n38174LxY2_1 : List ℤ :=
  [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def n38174LxY2_2 : List ℤ :=
  [0, 4, -2, 4, 4, 4, -2, -2, -2, 4, -2]

/-- n38174Lx: their vectors. -/
def n38174LxV2 : List (List ℤ) :=
  [n38174LxY2_0, n38174LxY2_1, n38174LxY2_2]

theorem n38174Lx_p0_0 :
    onGrp [187] (fun v add => liftListCheck v add 4 2 100 0
      [(LiftSearch.qIdx [187] [17], [17].prod),
        (LiftSearch.qIdx [187] [11], [11].prod)]
      [n38174LxY1_0, n38174LxY2_0] []) = true := by
  decide +kernel

theorem n38174Lx_p0_1 :
    onGrp [187] (fun v add => liftListCheck v add 4 2 100 0
      [(LiftSearch.qIdx [187] [17], [17].prod),
        (LiftSearch.qIdx [187] [11], [11].prod)]
      [n38174LxY1_0, n38174LxY2_1] []) = true := by
  decide +kernel

theorem n38174Lx_p0_2 :
    onGrp [187] (fun v add => liftListCheck v add 4 2 100 0
      [(LiftSearch.qIdx [187] [17], [17].prod),
        (LiftSearch.qIdx [187] [11], [11].prod)]
      [n38174LxY1_0, n38174LxY2_2] []) = true := by
  decide +kernel

/-- n38174Lx: the lifted search, 441 nodes, 2165 tries. -/
theorem n38174Lx_complete :
    @ListComplete (Grp [187]) _ (Grp.fintype [187] (by decide)) (Grp.indexed [187] (by decide))
      2 100 0 100 4 10 [] :=
  listComplete_grp (q₁ := [17]) (q₂ := [11]) (c₁ := 11) (c₂ := 17)
    (L₁ := n38174LxQ1) (L₂ := n38174LxQ2) (V₁ := n38174LxV1) (V₂ := n38174LxV2) _
    (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n38174Lx_p0_0 <|
      (onGrp_liftAll_cons₂ n38174Lx_p0_1 <|
      (onGrp_liftAll_cons₂ n38174Lx_p0_2 <|
      onGrp_liftAll_nil₂ (by decide)))) <|
    onGrp_liftAll_nil (by decide))

/-- N38174 SDS(374,116,16,[374]): no channel of order 2 on `Grp [187]`
fixed by `x ↦ 4x`. -/
theorem n38174_not_hasSDS : ¬ HasSDS (ZMod 374) 116 16 :=
  not_hasSDS_of_noTwistRow (ms := [374]) (ds := [187]) (as := [1])
    (us := [187]) (k := 116) (n := 100) (t := 4) (r := 10)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) n38174Lx_complete _

/-- n33150Lx: the coset-sum entries on `Grp [7]` (111 nodes). -/
def n33150LxQ1 : List (List ℕ) :=
  [[47, 56, 53], [50, 50, 62], [50, 56, 44], [56, 47, 53], [56, 50, 44]]

def n33150LxY1_0 : List ℤ :=
  [3, -3, -3, 6, -3, 6, 6]

def n33150LxY1_1 : List ℤ :=
  [12, 0, 0, 0, 0, 0, 0]

def n33150LxY1_2 : List ℤ :=
  [-6, 0, 0, 6, 0, 6, 6]

def n33150LxY1_3 : List ℤ :=
  [3, 6, 6, -3, 6, -3, -3]

def n33150LxY1_4 : List ℤ :=
  [-6, 6, 6, 0, 6, 0, 0]

/-- n33150Lx: their vectors. -/
def n33150LxV1 : List (List ℤ) :=
  [n33150LxY1_0, n33150LxY1_1, n33150LxY1_2, n33150LxY1_3, n33150LxY1_4]

/-- n33150Lx: the coset-sum entries on `Grp [25]` (2053 nodes). -/
def n33150LxQ2 : List (List ℕ) :=
  [[14, 14, 14, 14, 26]]

def n33150LxY2_0 : List ℤ :=
  [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- n33150Lx: their vectors. -/
def n33150LxV2 : List (List ℤ) :=
  [n33150LxY2_0]

theorem n33150Lx_p0_0_top :
    liftTop [175] 4 2 144 [7] [25] n33150LxY1_0 n33150LxY2_0 2 7 = true := by
  decide +kernel

theorem n33150Lx_p0_0_s0 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_0 n33150LxY2_0 [] 2 0 3 = true := by
  decide +kernel

theorem n33150Lx_p0_0_s1 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_0 n33150LxY2_0 [] 2 3 7 = true := by
  decide +kernel

theorem n33150Lx_p0_0 :
    onGrp [175] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [175] [7], [7].prod),
        (LiftSearch.qIdx [175] [25], [25].prod)]
      [n33150LxY1_0, n33150LxY2_0] []) = true :=
  liftCheck_of_slices (d := 2)
    [3, 7]
    n33150Lx_p0_0_top <|
    .cons n33150Lx_p0_0_s0 <|
    .cons n33150Lx_p0_0_s1 <|
    .single

theorem n33150Lx_p1_0_top :
    liftTop [175] 4 2 144 [7] [25] n33150LxY1_1 n33150LxY2_0 7 5 = true := by
  decide +kernel

theorem n33150Lx_p1_0_s0 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_1 n33150LxY2_0 [] 7 0 2 = true := by
  decide +kernel

theorem n33150Lx_p1_0_s1 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_1 n33150LxY2_0 [] 7 2 4 = true := by
  decide +kernel

theorem n33150Lx_p1_0_s2 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_1 n33150LxY2_0 [] 7 4 5 = true := by
  decide +kernel

theorem n33150Lx_p1_0 :
    onGrp [175] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [175] [7], [7].prod),
        (LiftSearch.qIdx [175] [25], [25].prod)]
      [n33150LxY1_1, n33150LxY2_0] []) = true :=
  liftCheck_of_slices (d := 7)
    [2, 4, 5]
    n33150Lx_p1_0_top <|
    .cons n33150Lx_p1_0_s0 <|
    .cons n33150Lx_p1_0_s1 <|
    .cons n33150Lx_p1_0_s2 <|
    .single

theorem n33150Lx_p2_0_top :
    liftTop [175] 4 2 144 [7] [25] n33150LxY1_2 n33150LxY2_0 1 3 = true := by
  decide +kernel

theorem n33150Lx_p2_0_s0 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_2 n33150LxY2_0 [] 1 0 1 = true := by
  decide +kernel

theorem n33150Lx_p2_0_s1 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_2 n33150LxY2_0 [] 1 1 2 = true := by
  decide +kernel

theorem n33150Lx_p2_0_s2 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_2 n33150LxY2_0 [] 1 2 3 = true := by
  decide +kernel

theorem n33150Lx_p2_0 :
    onGrp [175] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [175] [7], [7].prod),
        (LiftSearch.qIdx [175] [25], [25].prod)]
      [n33150LxY1_2, n33150LxY2_0] []) = true :=
  liftCheck_of_slices (d := 1)
    [1, 2, 3]
    n33150Lx_p2_0_top <|
    .cons n33150Lx_p2_0_s0 <|
    .cons n33150Lx_p2_0_s1 <|
    .cons n33150Lx_p2_0_s2 <|
    .single

theorem n33150Lx_p3_0_top :
    liftTop [175] 4 2 144 [7] [25] n33150LxY1_3 n33150LxY2_0 2 5 = true := by
  decide +kernel

theorem n33150Lx_p3_0_s0 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_3 n33150LxY2_0 [] 2 0 2 = true := by
  decide +kernel

theorem n33150Lx_p3_0_s1 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_3 n33150LxY2_0 [] 2 2 5 = true := by
  decide +kernel

theorem n33150Lx_p3_0 :
    onGrp [175] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [175] [7], [7].prod),
        (LiftSearch.qIdx [175] [25], [25].prod)]
      [n33150LxY1_3, n33150LxY2_0] []) = true :=
  liftCheck_of_slices (d := 2)
    [2, 5]
    n33150Lx_p3_0_top <|
    .cons n33150Lx_p3_0_s0 <|
    .cons n33150Lx_p3_0_s1 <|
    .single

theorem n33150Lx_p4_0_top :
    liftTop [175] 4 2 144 [7] [25] n33150LxY1_4 n33150LxY2_0 1 3 = true := by
  decide +kernel

theorem n33150Lx_p4_0_s0 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_4 n33150LxY2_0 [] 1 0 2 = true := by
  decide +kernel

theorem n33150Lx_p4_0_s1 :
    liftSlice [175] 4 2 144 0 [7] [25] n33150LxY1_4 n33150LxY2_0 [] 1 2 3 = true := by
  decide +kernel

theorem n33150Lx_p4_0 :
    onGrp [175] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [175] [7], [7].prod),
        (LiftSearch.qIdx [175] [25], [25].prod)]
      [n33150LxY1_4, n33150LxY2_0] []) = true :=
  liftCheck_of_slices (d := 1)
    [2, 3]
    n33150Lx_p4_0_top <|
    .cons n33150Lx_p4_0_s0 <|
    .cons n33150Lx_p4_0_s1 <|
    .single

/-- n33150Lx: the lifted search, 1702 nodes, 8510 tries. -/
theorem n33150Lx_complete :
    @ListComplete (Grp [175]) _ (Grp.fintype [175] (by decide)) (Grp.indexed [175] (by decide))
      2 144 0 144 4 12 [] :=
  listComplete_grp (q₁ := [7]) (q₂ := [25]) (c₁ := 25) (c₂ := 7)
    (L₁ := n33150LxQ1) (L₂ := n33150LxQ2) (V₁ := n33150LxV1) (V₂ := n33150LxV2) _
    (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n33150Lx_p0_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n33150Lx_p1_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n33150Lx_p2_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n33150Lx_p3_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n33150Lx_p4_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    onGrp_liftAll_nil (by decide))))))

/-- N33150 SDS(350,198,54,[350]): no channel of order 2 on `Grp [175]`
fixed by `x ↦ 4x`. -/
theorem n33150_not_hasSDS : ¬ HasSDS (ZMod 350) 198 54 :=
  not_hasSDS_of_noTwistRow (ms := [350]) (ds := [175]) (as := [1])
    (us := [175]) (k := 198) (n := 144) (t := 4) (r := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) n33150Lx_complete _

end SignedDifferenceSets.OddFibreRows
