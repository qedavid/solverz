module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 340–359 of `SignedDifferenceSets.RigidRows.Part17`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n64824_job0_slice340 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 13722 13821 = true := by
  decide +kernel

theorem n64824_job0_slice341 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 13821 13844 = true := by
  decide +kernel

theorem n64824_job0_slice342 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 13844 13873 = true := by
  decide +kernel

theorem n64824_job0_slice343 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 13873 13962 = true := by
  decide +kernel

theorem n64824_job0_slice344 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 13962 13987 = true := by
  decide +kernel

theorem n64824_job0_slice345 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 13987 14085 = true := by
  decide +kernel

theorem n64824_job0_slice346 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 14085 14114 = true := by
  decide +kernel

theorem n64824_job0_slice347 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 14114 14218 = true := by
  decide +kernel

theorem n64824_job0_slice348 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 14218 14338 = true := by
  decide +kernel

theorem n64824_job0_slice349 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 14338 14780 = true := by
  decide +kernel

theorem n64824_job0_slice350 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 14780 14906 = true := by
  decide +kernel

theorem n64824_job0_slice351 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 14906 15024 = true := by
  decide +kernel

theorem n64824_job0_slice352 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 15024 15147 = true := by
  decide +kernel

theorem n64824_job0_slice353 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 15147 15358 = true := by
  decide +kernel

theorem n64824_job0_slice354 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 0)) 4 15358 16588 = true := by
  decide +kernel

theorem n64824_job1_slice0 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 5)) 4 0 373 = true := by
  decide +kernel

theorem n64824_job1_slice1 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 5)) 4 373 450 = true := by
  decide +kernel

theorem n64824_job1_slice2 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 5)) 4 450 527 = true := by
  decide +kernel

theorem n64824_job1_slice3 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 5)) 4 527 656 = true := by
  decide +kernel

theorem n64824_job1_slice4 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 5)) 4 656 940 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
