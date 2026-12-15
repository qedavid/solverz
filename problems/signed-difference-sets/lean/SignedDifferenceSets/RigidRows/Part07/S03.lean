module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 60–73 of `SignedDifferenceSets.RigidRows.Part07`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n7767_job1_slice19 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 90 93 = true := by
  decide +kernel

theorem n7767_job1_slice20 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 93 98 = true := by
  decide +kernel

theorem n7767_job1_slice21 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 98 101 = true := by
  decide +kernel

theorem n7767_job1_slice22 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 101 102 = true := by
  decide +kernel

theorem n7767_job1_slice23 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 102 104 = true := by
  decide +kernel

theorem n7767_job1_slice24 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 104 105 = true := by
  decide +kernel

theorem n7767_job1_slice25 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 105 108 = true := by
  decide +kernel

theorem n7767_job1_slice26 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 108 114 = true := by
  decide +kernel

theorem n7767_job1_slice27 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 114 130 = true := by
  decide +kernel

theorem n7767_job1_slice28 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 130 142 = true := by
  decide +kernel

theorem n7767_job1_slice29 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 142 145 = true := by
  decide +kernel

theorem n7767_job1_slice30 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 145 147 = true := by
  decide +kernel

theorem n7767_job1_slice31 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 147 156 = true := by
  decide +kernel

theorem n7767_job1_slice32 : fibSlice [2, 15] [2, 5] [0, 1, 5, 6] 6 147 98 7 133
    ([0, 1, 5, 6].map (rigidG 14 (-7) 5)) 5 156 168 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
