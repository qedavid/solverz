module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 0–19 of `SignedDifferenceSets.RigidRows.Part01`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n43626_job0_slice0 : fibSlice [1, 44] [1, 22] [0, 1, 2, 11] 9 301 132 13 229
    ([0, 1, 2, 11].map (rigidG 11 (-13) 0)) 1 0 4 = true := by
  decide +kernel

theorem n43626_job0_slice1 : fibSlice [1, 44] [1, 22] [0, 1, 2, 11] 9 301 132 13 229
    ([0, 1, 2, 11].map (rigidG 11 (-13) 0)) 1 4 7 = true := by
  decide +kernel

theorem n43626_job1_slice0 : fibSlice [1, 44] [1, 22] [0, 1, 2, 11] 9 301 132 13 229
    ([0, 1, 2, 11].map (rigidG 11 (-13) 11)) 1 0 4 = true := by
  decide +kernel

theorem n43626_job1_slice1 : fibSlice [1, 44] [1, 22] [0, 1, 2, 11] 9 301 132 13 229
    ([0, 1, 2, 11].map (rigidG 11 (-13) 11)) 1 4 7 = true := by
  decide +kernel

theorem n43578_job0_slice0 : fibSlice [1, 44] [1, 22] [0, 1, 2, 11] 9 255 86 13 185
    ([0, 1, 2, 11].map (rigidG 9 (-13) 0)) 1 0 4 = true := by
  decide +kernel

theorem n43578_job0_slice1 : fibSlice [1, 44] [1, 22] [0, 1, 2, 11] 9 255 86 13 185
    ([0, 1, 2, 11].map (rigidG 9 (-13) 0)) 1 4 7 = true := by
  decide +kernel

theorem n43578_job1_slice0 : fibSlice [1, 44] [1, 22] [0, 1, 2, 11] 9 255 86 13 185
    ([0, 1, 2, 11].map (rigidG 9 (-13) 11)) 1 0 4 = true := by
  decide +kernel

theorem n43578_job1_slice1 : fibSlice [1, 44] [1, 22] [0, 1, 2, 11] 9 255 86 13 185
    ([0, 1, 2, 11].map (rigidG 9 (-13) 11)) 1 4 7 = true := by
  decide +kernel

theorem n26476_job0_slice0 : fibSlice [45] [9] [0, 1, 3] 7 267 11 2 61
    ([0, 1, 3].map (rigidG 5 16 0)) 2 0 13 = true := by
  decide +kernel

theorem n26476_job0_slice1 : fibSlice [45] [9] [0, 1, 3] 7 267 11 2 61
    ([0, 1, 3].map (rigidG 5 16 0)) 2 13 20 = true := by
  decide +kernel

theorem n26476_job0_slice2 : fibSlice [45] [9] [0, 1, 3] 7 267 11 2 61
    ([0, 1, 3].map (rigidG 5 16 0)) 2 20 27 = true := by
  decide +kernel

theorem n26476_job0_slice3 : fibSlice [45] [9] [0, 1, 3] 7 267 11 2 61
    ([0, 1, 3].map (rigidG 5 16 0)) 2 27 34 = true := by
  decide +kernel

theorem n26476_job0_slice4 : fibSlice [45] [9] [0, 1, 3] 7 267 11 2 61
    ([0, 1, 3].map (rigidG 5 16 0)) 2 34 46 = true := by
  decide +kernel

theorem n50514_job0_slice0 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 0 8 = true := by
  decide +kernel

theorem n50514_job0_slice1 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 8 11 = true := by
  decide +kernel

theorem n50514_job0_slice2 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 11 13 = true := by
  decide +kernel

theorem n50514_job0_slice3 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 13 17 = true := by
  decide +kernel

theorem n50514_job0_slice4 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 17 22 = true := by
  decide +kernel

theorem n50514_job0_slice5 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 22 24 = true := by
  decide +kernel

theorem n50514_job0_slice6 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 24 27 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
