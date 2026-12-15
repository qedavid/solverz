module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 20–22 of `SignedDifferenceSets.RigidRows.Part02`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n35571_job1_slice9 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 93 106 = true := by
  decide +kernel

theorem n35571_job1_slice10 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 106 120 = true := by
  decide +kernel

theorem n35571_job1_slice11 : fibSlice [1, 20] [1, 10] [0, 1, 2, 5] 18 333 44 17 127
    ([0, 1, 2, 5].map (rigidG 11 17 5)) 2 120 165 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
