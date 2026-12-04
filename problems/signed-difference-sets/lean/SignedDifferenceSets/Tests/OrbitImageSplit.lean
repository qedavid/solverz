module

public import SignedDifferenceSets.OrbitImageSplit

/-!
# Tests for `OrbitImageSplit` (rule F2 split by frontier node)

Controls: the known sets N157 (35, 19, 3) on `ZMod 35` and N31 (20, 11, 2) on `ZMod 20`: at
several depths (inside a level and past a level's leaves) some slice of the frontier fails.
A row (N1107, Part01) closes through two slices. Refusals: a top that undercounts the frontier,
a chain level that is not a quotient, and a slice cut short of the frontier's end leaves a node
unchecked (its top is false).
-/

@[expose] public section

namespace SignedDifferenceSets.OrbitImage.SplitTests

example : f2Top [35] 19 3 11 2 [[5]] 2 1000 = true := by decide +kernel

example : f2Slice [35] 19 3 11 2 [[5]] 2 0 1000 = false := by decide +kernel

example : f2Slice [35] 19 3 11 2 [[7]] 3 0 1000 = false := by decide +kernel

example : f2Slice [20] 11 2 7 3 [[2], [4]] 1 0 1000 = false := by decide +kernel

example : f2Slice [20] 11 2 7 3 [[2], [4]] 4 0 1000 = false := by decide +kernel

example : f2Slice [20] 11 2 7 3 [[2], [4]] 8 0 1000 = false := by decide +kernel

example : f2Slice [20] 11 2 7 3 [[5], [10]] 6 0 1000 = false := by decide +kernel

/-- N1107 through two slices of its frontier two steps down. -/
example : ¬ HasSDS (ZMod 77) 36 13 :=
  not_hasSDS_of_f2Row (ms := [77]) (s := 32) (qs := [23]) (t := 23) (fs := [1]) (dss := [[7]])
    (by decide +kernel)
    (f2Check_of_slices (d := 2) [1, 1000] (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) .single))) _

/-- Refused: a top that undercounts the frontier. -/
example : f2Top [77] 36 13 32 23 [[7]] 2 0 = false := by decide +kernel

/-- Refused: `[3]` is not a quotient of `ZMod 35` (the level's start stays a failing node). -/
example : f2Slice [35] 19 3 11 2 [[3]] 4 0 1000 = false := by decide +kernel

end SignedDifferenceSets.OrbitImage.SplitTests
