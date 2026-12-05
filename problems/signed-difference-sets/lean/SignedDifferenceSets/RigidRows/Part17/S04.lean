module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 80–99 of `SignedDifferenceSets.RigidRows.Part17`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n64824_job0_slice80 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 3934 3948 = true := by
  decide +kernel

theorem n64824_job0_slice81 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 3948 3965 = true := by
  decide +kernel

theorem n64824_job0_slice82 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 3965 4048 = true := by
  decide +kernel

theorem n64824_job0_slice83 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4048 4063 = true := by
  decide +kernel

theorem n64824_job0_slice84 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4063 4077 = true := by
  decide +kernel

theorem n64824_job0_slice85 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4077 4091 = true := by
  decide +kernel

theorem n64824_job0_slice86 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4091 4106 = true := by
  decide +kernel

theorem n64824_job0_slice87 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4106 4172 = true := by
  decide +kernel

theorem n64824_job0_slice88 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4172 4215 = true := by
  decide +kernel

theorem n64824_job0_slice89 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4215 4232 = true := by
  decide +kernel

theorem n64824_job0_slice90 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4232 4256 = true := by
  decide +kernel

theorem n64824_job0_slice91 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4256 4344 = true := by
  decide +kernel

theorem n64824_job0_slice92 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4344 4380 = true := by
  decide +kernel

theorem n64824_job0_slice93 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4380 4488 = true := by
  decide +kernel

theorem n64824_job0_slice94 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4488 4737 = true := by
  decide +kernel

theorem n64824_job0_slice95 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4737 4800 = true := by
  decide +kernel

theorem n64824_job0_slice96 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4800 4822 = true := by
  decide +kernel

theorem n64824_job0_slice97 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4822 4853 = true := by
  decide +kernel

theorem n64824_job0_slice98 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4853 4907 = true := by
  decide +kernel

theorem n64824_job0_slice99 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 4907 4921 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
