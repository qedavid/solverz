module

public import SignedDifferenceSets.TwoAdicJoinRows.ShapesA

/-!
# Tests of the channel join (`TwoAdicJoin`)

The control shape `Z4 × Z3`, `q = 7` (below the threshold): its checks hold, and with `r ∣ b`
(contraction options = channel options) the search finds joins (`dfs … = false`). The stored
sets O149 (120, 51, 2) and O39 (300, 55, 6) on `Z120`, `Z300`: the channel residues of their
normalised contraction onto `Z4 × Z3` (computed by `scratch/w19/l2r2/control.py`) lie in the
options and pass every test. Broken inputs are refused: a wrong table entry, a dropped option,
a wrong modulus, a row with `r ∣ b`, the shape search with a contraction option dropped.
-/

@[expose] public section

namespace SignedDifferenceSets.TwoAdicJoinTests

open TwoAdicJoin TwoAdicJoinRows.ShapesA

set_option maxRecDepth 100000

/-! ### Shape q7r3z4: U = Z4, q = 7, r = 3 -/

/-- The real character table of `Grp [4]`. -/
def q7r3z4T : List (List ℤ) :=
  [[1, 1, 1, 1], [1, 0, -1, 0], [1, -1, 1, -1], [1, 0, -1, 0]]

/-- The tests of the subgroups of the dual, by channel position. -/
def q7r3z4Tests : List (List Test) :=
  [[], [⟨[(0, 1), (1, 1)], [0, 2], 2⟩, ⟨[(0, 1), (1, -1)], [1, 3], 2⟩], [⟨[(0, 1), (1, 1), (2, 2)],
  [0], 4⟩, ⟨[(0, 1), (1, -1)], [1], 4⟩, ⟨[(0, 1), (1, 1), (2, -2)], [2], 4⟩]]

/-- Channel options (residues mod 4). -/
def q7r3z4C : List (List ℤ) :=
  [[2, 2, 3], [3, 0, 0], [3, 2, 2], [2, 3, 2], [0, 0, 3], [0, 3, 0]]

/-- Options of the contraction to `ZMod 3` with `3 ∤ b`. -/
def q7r3z4W : List (List ℤ) :=
  [[0, 0, 3], [2, 3, 2], [0, 3, 0], [3, 0, 0], [2, 2, 3], [3, 2, 2]]


/-- The control shape's checks hold. -/
theorem z4_check : onGrp [4] (fun N add => joinCheck N add 3 7 9 3 2 [0, 1, 2] [0, 0, 0] [0, 3,
    2, 1] [0, 2,
    1] q7r3z4T q7r3z4Tests q7r3z4C q7r3z4W) = true := by
  decide +kernel

/-- With `r ∣ b` there are joins: the search is not empty by construction. -/
theorem z4_joins : dfs 3 [] (levels 3 q7r3z4C q7r3z4C q7r3z4Tests) = false := by
  decide +kernel

/-- O149: its channel residues (b = -6, 3 ∣ b). -/
def o149V : List (List ℤ) := [[2, 2, 3], [2, 2, 3], [2, 2, 3]]

theorem o149_mem : o149V.all (fun o => decide (o ∈ q7r3z4C)) = true := by decide +kernel

theorem o149_pass : (List.range 3).all (fun p =>
    (q7r3z4Tests.getD p []).all (passB 3 (o149V.take (p + 1)))) = true := by
  decide +kernel

/-- O39: its channel residues (b = 9, 3 ∣ b). -/
def o39V : List (List ℤ) := [[3, 2, 2], [3, 2, 2], [3, 0, 0]]

theorem o39_mem : o39V.all (fun o => decide (o ∈ q7r3z4C)) = true := by decide +kernel

theorem o39_pass : (List.range 3).all (fun p =>
    (q7r3z4Tests.getD p []).all (passB 3 (o39V.take (p + 1)))) = true := by
  decide +kernel

/-- A wrong table entry is refused. -/
def brokenT : List (List ℤ) := [[1, 1, 1, 1], [1, 0, 1, 0], [1, -1, 1, -1], [1, 0, -1, 0]]

theorem broken_table : onGrp [4] (fun N add => tabOK N add [0, 3, 2, 1] brokenT) = false := by
  decide +kernel

/-- A dropped channel option is refused. -/
theorem broken_drop : onGrp [4] (fun N add => joinCheck N add 3 7 9 3 2 [0, 1, 2] [0, 0, 0] [0,
    3, 2, 1] [0, 2,
    1] q7r3z4T q7r3z4Tests q7r3z4C.tail q7r3z4W) = false := by
  decide +kernel

/-- A test with a wrong modulus is refused. -/
def brokenTests : List (List Test) :=
  [[], [⟨[(0, 1), (1, 1)], [0, 2], 2⟩, ⟨[(0, 1), (1, -1)], [1, 3], 2⟩], [⟨[(0, 1), (1, 1), (2, 2)],
  [0], 4⟩, ⟨[(0, 1), (1, -1)], [1], 4⟩, ⟨[(0, 1), (1, 1), (2, -2)], [2], 8⟩]]

theorem broken_modulus : onGrp [4] (fun N add => joinCheck N add 3 7 9 3 2 [0, 1, 2] [0, 0, 0]
    [0, 3, 2, 1] [0, 2,
    1] q7r3z4T brokenTests q7r3z4C q7r3z4W) = false := by
  decide +kernel

/-- O149's parameters on `Z2 × Z4 × Z3`: `3 ∣ b` for the sign `+`, so `JoinRow` fails. -/
theorem broken_row : ¬ JoinRow [120] [2, 4] 3 7 1 51 2 17 := by decide

/-- The shape search of `Z2 × Z4`, `q = 7`, with the contraction options of `3 ∣ b`: joins. -/
theorem broken_sign : dfs 3 [] (levels 6 q7r3aC q7r3aC q7r3aTests) = false := by
  decide +kernel

end SignedDifferenceSets.TwoAdicJoinTests
