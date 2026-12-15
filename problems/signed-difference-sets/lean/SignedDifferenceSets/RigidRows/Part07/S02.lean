module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 40–59 of `SignedDifferenceSets.RigidRows.Part07`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n7767_job0_slice40 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 0)) 5 163 168 = true := by
  decide +kernel

theorem n7767_job1_slice0 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 0 18 = true := by
  decide +kernel

theorem n7767_job1_slice1 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 18 30 = true := by
  decide +kernel

theorem n7767_job1_slice2 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 30 33 = true := by
  decide +kernel

theorem n7767_job1_slice3 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 33 35 = true := by
  decide +kernel

theorem n7767_job1_slice4 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 35 42 = true := by
  decide +kernel

theorem n7767_job1_slice5 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 42 45 = true := by
  decide +kernel

theorem n7767_job1_slice6 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 45 46 = true := by
  decide +kernel

theorem n7767_job1_slice7 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 46 48 = true := by
  decide +kernel

theorem n7767_job1_slice8 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 48 49 = true := by
  decide +kernel

theorem n7767_job1_slice9 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 49 52 = true := by
  decide +kernel

theorem n7767_job1_slice10 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 52 57 = true := by
  decide +kernel

theorem n7767_job1_slice11 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 57 61 = true := by
  decide +kernel

theorem n7767_job1_slice12 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 61 64 = true := by
  decide +kernel

theorem n7767_job1_slice13 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 64 73 = true := by
  decide +kernel

theorem n7767_job1_slice14 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 73 83 = true := by
  decide +kernel

theorem n7767_job1_slice15 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 83 86 = true := by
  decide +kernel

theorem n7767_job1_slice16 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 86 87 = true := by
  decide +kernel

theorem n7767_job1_slice17 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 87 89 = true := by
  decide +kernel

theorem n7767_job1_slice18 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 89 90 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
