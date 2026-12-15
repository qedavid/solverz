module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 700–701 of `SignedDifferenceSets.RigidRows.Part17`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n64824_job1_slice345 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 5)) 4 15228 15775 = true := by
  decide +kernel

theorem n64824_job1_slice346 : fibSlice [30] [10] [0, 1, 2, 5] 16 293 4 17 47
    ([0, 1, 2, 5].map (rigidG 3 17 5)) 4 15775 16588 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
