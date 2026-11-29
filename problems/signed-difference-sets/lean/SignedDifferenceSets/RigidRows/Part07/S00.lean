module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 0–19 of `SignedDifferenceSets.RigidRows.Part07`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n7767_job0_slice0 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 0 13 = true := by
  decide +kernel

theorem n7767_job0_slice1 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 13 22 = true := by
  decide +kernel

theorem n7767_job0_slice2 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 22 31 = true := by
  decide +kernel

theorem n7767_job0_slice3 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 31 34 = true := by
  decide +kernel

theorem n7767_job0_slice4 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 34 35 = true := by
  decide +kernel

theorem n7767_job0_slice5 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 35 42 = true := by
  decide +kernel

theorem n7767_job0_slice6 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 42 44 = true := by
  decide +kernel

theorem n7767_job0_slice7 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 44 45 = true := by
  decide +kernel

theorem n7767_job0_slice8 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 45 46 = true := by
  decide +kernel

theorem n7767_job0_slice9 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 46 48 = true := by
  decide +kernel

theorem n7767_job0_slice10 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 48 49 = true := by
  decide +kernel

theorem n7767_job0_slice11 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 49 50 = true := by
  decide +kernel

theorem n7767_job0_slice12 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 50 53 = true := by
  decide +kernel

theorem n7767_job0_slice13 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 53 59 = true := by
  decide +kernel

theorem n7767_job0_slice14 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 59 61 = true := by
  decide +kernel

theorem n7767_job0_slice15 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 61 64 = true := by
  decide +kernel

theorem n7767_job0_slice16 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 64 72 = true := by
  decide +kernel

theorem n7767_job0_slice17 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 72 80 = true := by
  decide +kernel

theorem n7767_job0_slice18 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 80 85 = true := by
  decide +kernel

theorem n7767_job0_slice19 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 85 86 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
