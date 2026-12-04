module

public import SignedDifferenceSets.RuleT

/-!
# Tests for rule T (`RuleT.lean`)

Controls from stored sets (`scratch/w19/tan/rt/ctl.py`): the line-0 channel of O25 (`(3; Z_7; 4)`),
O23 (`(3; Z_5; 4)`) and O235 (`(5; Z_7; 4)`), divided by `p`, is invariant under `w ↦ t w` (centre
`0`) and passes every gap (`leafKill = false`), so the search on those triples finds it
(`ruleTSearch = false`). The nsc triple `(3; Z_23; 16)` has channels (R82: 12), so its search
fails too. Broken data are refused: a corrupted O25 channel is killed, wrong labels fail `LabOK`, a
wrong count table fails `CntOK`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.RuleT

open SignedDifferenceSets.RuleT

/-- The table of `cntL` for `g < r`, `j, j' < J`. -/
def tabOf (r : ℕ) (lab : List ℕ) (J : ℕ) : List (List (List ℕ)) :=
  (List.range r).map fun g => (List.range J).map fun j => (List.range J).map fun j' =>
    cntL r lab g j j'

example : CntOK 7 [0, 1, 1, 2, 1, 2, 2] (tabOf 7 [0, 1, 1, 2, 1, 2, 2] 3) 3 := by decide +kernel

/-- O25's channel passes every gap. -/
example : leafKill 3 7 4 2 (tabOf 7 [0, 1, 1, 2, 1, 2, 2] 3)
    [[0, -1, -1], [0, 1, 1], [0, 0, 0]] = false := by
  decide +kernel

/-- O23's channel passes every gap. -/
example : leafKill 3 5 4 2 (tabOf 5 [0, 1, 2, 2, 1] 3)
    [[0, 0, 0], [0, 1, 0], [0, 0, 1]] = false := by
  decide +kernel

/-- O235's channel passes every gap. -/
example : leafKill 5 7 4 2 (tabOf 7 [0, 1, 1, 2, 1, 2, 2] 3)
    [[0, 1, 1, 1, 1], [0, 0, 0, 0, 0], [0, -1, -1, -1, -1]] = false := by
  decide +kernel

/-- The labels of O25's triple are valid. -/
example : LabOK 7 16 [0, 1, 3] [0, 1, 1, 2, 1, 2, 2] := by decide +kernel

/-- The searches on the stored sets' triples find their channels. -/
example : ruleTSearch 3 7 4 2 [0, 1, 3] [0, 1, 1, 2, 1, 2, 2]
    (tabOf 7 [0, 1, 1, 2, 1, 2, 2] 3) 1 0 = false := by decide +kernel

example : ruleTSearch 3 5 4 2 [0, 1, 2] [0, 1, 2, 2, 1] (tabOf 5 [0, 1, 2, 2, 1] 3) 1 0 =
    false := by
  decide +kernel

example : ruleTSearch 5 7 4 2 [0, 1, 3] [0, 1, 1, 2, 1, 2, 2]
    (tabOf 7 [0, 1, 1, 2, 1, 2, 2] 3) 1 0 = false := by decide +kernel

/-- `(3; Z_23; 16)` (nsc, `t = 25`) has channels. -/
example : ruleTSearch 3 23 144 6 [0, 1, 5]
    [0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 2, 2, 2, 2]
    (tabOf 23 [0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 2, 1, 2, 2, 2, 2] 3) 1 0 =
      false := by
  decide +kernel

/-- A corrupted O25 channel is killed. -/
example : leafKill 3 7 4 2 (tabOf 7 [0, 1, 1, 2, 1, 2, 2] 3)
    [[0, -1, -1], [0, 1, 0], [0, 0, 0]] = true := by
  decide +kernel

/-- Wrong labels (`3` and `5` swapped orbits) fail `LabOK`. -/
example : ¬ LabOK 7 16 [0, 1, 3] [0, 1, 1, 1, 2, 2, 2] := by decide +kernel

/-- A table from other labels fails `CntOK`. -/
example : ¬ CntOK 7 [0, 1, 1, 2, 1, 2, 2] (tabOf 7 [0, 1, 1, 1, 2, 2, 2] 3) 3 := by decide +kernel

end SignedDifferenceSets.Tests.RuleT
