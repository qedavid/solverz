module

public import SignedDifferenceSets.OddFibre

/-!
# Rows with U = C₂ closed by lifted lists, part 02

2 rows (N38176, N38214): no channel of order 2 (`not_hasSDS_of_noTwistRow`) (R93, Angle 1; generated
by `solver/oddfibrerows.py`).
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

set_option maxRecDepth 100000
set_option Elab.async false

/-- n38176Lx: the coset-sum entries on `Grp [17]` (3329 nodes). -/
def n38176LxQ1 : List (List ℕ) :=
  [[22, 22, 22, 22, 34]]

def n38176LxY1_0 : List ℤ :=
  [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- n38176Lx: their vectors. -/
def n38176LxV1 : List (List ℤ) :=
  [n38176LxY1_0]

/-- n38176Lx: the coset-sum entries on `Grp [11]` (58 nodes). -/
def n38176LxQ2 : List (List ℕ) :=
  [[34, 34, 46], [34, 38, 26], [38, 34, 26]]

def n38176LxY2_0 : List ℤ :=
  [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def n38176LxY2_1 : List ℤ :=
  [-8, 0, 4, 0, 0, 0, 4, 4, 4, 0, 4]

def n38176LxY2_2 : List ℤ :=
  [-8, 4, 0, 4, 4, 4, 0, 0, 0, 4, 0]

/-- n38176Lx: their vectors. -/
def n38176LxV2 : List (List ℤ) :=
  [n38176LxY2_0, n38176LxY2_1, n38176LxY2_2]

theorem n38176Lx_p0_0_top :
    liftTop [187] 4 2 144 [17] [11] n38176LxY1_0 n38176LxY2_0 1 3 = true := by
  decide +kernel

theorem n38176Lx_p0_0_s0 :
    liftSlice [187] 4 2 144 0 [17] [11] n38176LxY1_0 n38176LxY2_0 [] 1 0 2 = true := by
  decide +kernel

theorem n38176Lx_p0_0_s1 :
    liftSlice [187] 4 2 144 0 [17] [11] n38176LxY1_0 n38176LxY2_0 [] 1 2 3 = true := by
  decide +kernel

theorem n38176Lx_p0_0 :
    onGrp [187] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [187] [17], [17].prod),
        (LiftSearch.qIdx [187] [11], [11].prod)]
      [n38176LxY1_0, n38176LxY2_0] []) = true :=
  liftCheck_of_slices (d := 1)
    [2, 3]
    n38176Lx_p0_0_top <|
    .cons n38176Lx_p0_0_s0 <|
    .cons n38176Lx_p0_0_s1 <|
    .single

theorem n38176Lx_p0_1 :
    onGrp [187] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [187] [17], [17].prod),
        (LiftSearch.qIdx [187] [11], [11].prod)]
      [n38176LxY1_0, n38176LxY2_1] []) = true := by
  decide +kernel

theorem n38176Lx_p0_2 :
    onGrp [187] (fun v add => liftListCheck v add 4 2 144 0
      [(LiftSearch.qIdx [187] [17], [17].prod),
        (LiftSearch.qIdx [187] [11], [11].prod)]
      [n38176LxY1_0, n38176LxY2_2] []) = true := by
  decide +kernel

/-- n38176Lx: the lifted search, 775 nodes, 3875 tries. -/
theorem n38176Lx_complete :
    @ListComplete (Grp [187]) _ (Grp.fintype [187] (by decide)) (Grp.indexed [187] (by decide))
      2 144 0 144 4 12 [] :=
  listComplete_grp (q₁ := [17]) (q₂ := [11]) (c₁ := 11) (c₂ := 17)
    (L₁ := n38176LxQ1) (L₂ := n38176LxQ2) (V₁ := n38176LxV1) (V₂ := n38176LxV2) _
    (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n38176Lx_p0_0 <|
      (onGrp_liftAll_cons₂ n38176Lx_p0_1 <|
      (onGrp_liftAll_cons₂ n38176Lx_p0_2 <|
      onGrp_liftAll_nil₂ (by decide)))) <|
    onGrp_liftAll_nil (by decide))

/-- N38176 SDS(374,152,8,[374]): no channel of order 2 on `Grp [187]`
fixed by `x ↦ 4x`. -/
theorem n38176_not_hasSDS : ¬ HasSDS (ZMod 374) 152 8 :=
  not_hasSDS_of_noTwistRow (ms := [374]) (ds := [187]) (as := [1])
    (us := [187]) (k := 152) (n := 144) (t := 4) (r := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) n38176Lx_complete _

/-- n38214Lx: the coset-sum entries on `Grp [17]` (5940 nodes). -/
def n38214LxQ1 : List (List ℕ) :=
  [[22, 22, 22, 22, 36]]

def n38214LxY1_0 : List ℤ :=
  [14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- n38214Lx: their vectors. -/
def n38214LxV1 : List (List ℤ) :=
  [n38214LxY1_0]

/-- n38214Lx: the coset-sum entries on `Grp [11]` (76 nodes). -/
def n38214LxQ2 : List (List ℕ) :=
  [[34, 34, 48]]

def n38214LxY2_0 : List ℤ :=
  [14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- n38214Lx: their vectors. -/
def n38214LxV2 : List (List ℤ) :=
  [n38214LxY2_0]

theorem n38214Lx_p0_0_top :
    liftTop [187] 4 2 196 [17] [11] n38214LxY1_0 n38214LxY2_0 2 13 = true := by
  decide +kernel

theorem n38214Lx_p0_0_s0 :
    liftSlice [187] 4 2 196 0 [17] [11] n38214LxY1_0 n38214LxY2_0 [] 2 0 6 = true := by
  decide +kernel

theorem n38214Lx_p0_0_s1 :
    liftSlice [187] 4 2 196 0 [17] [11] n38214LxY1_0 n38214LxY2_0 [] 2 6 9 = true := by
  decide +kernel

theorem n38214Lx_p0_0_s2 :
    liftSlice [187] 4 2 196 0 [17] [11] n38214LxY1_0 n38214LxY2_0 [] 2 9 13 = true := by
  decide +kernel

theorem n38214Lx_p0_0 :
    onGrp [187] (fun v add => liftListCheck v add 4 2 196 0
      [(LiftSearch.qIdx [187] [17], [17].prod),
        (LiftSearch.qIdx [187] [11], [11].prod)]
      [n38214LxY1_0, n38214LxY2_0] []) = true :=
  liftCheck_of_slices (d := 2)
    [6, 9, 13]
    n38214Lx_p0_0_top <|
    .cons n38214Lx_p0_0_s0 <|
    .cons n38214Lx_p0_0_s1 <|
    .cons n38214Lx_p0_0_s2 <|
    .single

/-- n38214Lx: the lifted search, 599 nodes, 2995 tries. -/
theorem n38214Lx_complete :
    @ListComplete (Grp [187]) _ (Grp.fintype [187] (by decide)) (Grp.indexed [187] (by decide))
      2 196 0 196 4 14 [] :=
  listComplete_grp (q₁ := [17]) (q₂ := [11]) (c₁ := 11) (c₂ := 17)
    (L₁ := n38214LxQ1) (L₂ := n38214LxQ2) (V₁ := n38214LxV1) (V₂ := n38214LxV2) _
    (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) <|
    (onGrp_liftAll_cons
      (onGrp_liftAll_cons₂ n38214Lx_p0_0 <|
      onGrp_liftAll_nil₂ (by decide)) <|
    onGrp_liftAll_nil (by decide))

/-- N38214 SDS(374,292,96,[374]): no channel of order 2 on `Grp [187]`
fixed by `x ↦ 4x`. -/
theorem n38214_not_hasSDS : ¬ HasSDS (ZMod 374) 292 96 :=
  not_hasSDS_of_noTwistRow (ms := [374]) (ds := [187]) (as := [1])
    (us := [187]) (k := 292) (n := 196) (t := 4) (r := 14)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) n38214Lx_complete _

end SignedDifferenceSets.OddFibreRows
