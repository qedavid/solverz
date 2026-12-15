module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 0–19 of `SignedDifferenceSets.RigidRows.Part02`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n35571_job0_slice0 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 0 34 = true := by
  decide +kernel

theorem n35571_job0_slice1 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 34 44 = true := by
  decide +kernel

theorem n35571_job0_slice2 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 44 50 = true := by
  decide +kernel

theorem n35571_job0_slice3 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 50 61 = true := by
  decide +kernel

theorem n35571_job0_slice4 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 61 65 = true := by
  decide +kernel

theorem n35571_job0_slice5 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 65 75 = true := by
  decide +kernel

theorem n35571_job0_slice6 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 75 79 = true := by
  decide +kernel

theorem n35571_job0_slice7 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 79 90 = true := by
  decide +kernel

theorem n35571_job0_slice8 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 90 101 = true := by
  decide +kernel

theorem n35571_job0_slice9 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 101 108 = true := by
  decide +kernel

theorem n35571_job0_slice10 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 0)) 2 108 165 = true := by
  decide +kernel

theorem n35571_job1_slice0 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 0 33 = true := by
  decide +kernel

theorem n35571_job1_slice1 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 33 38 = true := by
  decide +kernel

theorem n35571_job1_slice2 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 38 49 = true := by
  decide +kernel

theorem n35571_job1_slice3 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 49 60 = true := by
  decide +kernel

theorem n35571_job1_slice4 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 60 64 = true := by
  decide +kernel

theorem n35571_job1_slice5 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 64 74 = true := by
  decide +kernel

theorem n35571_job1_slice6 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 74 78 = true := by
  decide +kernel

theorem n35571_job1_slice7 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 78 89 = true := by
  decide +kernel

theorem n35571_job1_slice8 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 89 93 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
