module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 500–508 of `SignedDifferenceSets.RigidRows.Part15`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n35517_job1_slice246 : fibSlice [3, 10] [3, 2] [0, 1, 2, 3] 12 303 14 17 73
    ([0, 1, 2, 3].map (rigidG 15 (-17) 1)) 4 4443 4474 = true := by
  decide +kernel

theorem n35517_job1_slice247 : fibSlice [3, 10] [3, 2] [0, 1, 2, 3] 12 303 14 17 73
    ([0, 1, 2, 3].map (rigidG 15 (-17) 1)) 4 4474 4534 = true := by
  decide +kernel

theorem n35517_job1_slice248 : fibSlice [3, 10] [3, 2] [0, 1, 2, 3] 12 303 14 17 73
    ([0, 1, 2, 3].map (rigidG 15 (-17) 1)) 4 4534 4561 = true := by
  decide +kernel

theorem n35517_job1_slice249 : fibSlice [3, 10] [3, 2] [0, 1, 2, 3] 12 303 14 17 73
    ([0, 1, 2, 3].map (rigidG 15 (-17) 1)) 4 4561 4581 = true := by
  decide +kernel

theorem n35517_job1_slice250 : fibSlice [3, 10] [3, 2] [0, 1, 2, 3] 12 303 14 17 73
    ([0, 1, 2, 3].map (rigidG 15 (-17) 1)) 4 4581 4605 = true := by
  decide +kernel

theorem n35517_job1_slice251 : fibSlice [3, 10] [3, 2] [0, 1, 2, 3] 12 303 14 17 73
    ([0, 1, 2, 3].map (rigidG 15 (-17) 1)) 4 4605 4665 = true := by
  decide +kernel

theorem n35517_job1_slice252 : fibSlice [3, 10] [3, 2] [0, 1, 2, 3] 12 303 14 17 73
    ([0, 1, 2, 3].map (rigidG 15 (-17) 1)) 4 4665 4707 = true := by
  decide +kernel

theorem n35517_job1_slice253 : fibSlice [3, 10] [3, 2] [0, 1, 2, 3] 12 303 14 17 73
    ([0, 1, 2, 3].map (rigidG 15 (-17) 1)) 4 4707 4738 = true := by
  decide +kernel

theorem n35517_job1_slice254 : fibSlice [3, 10] [3, 2] [0, 1, 2, 3] 12 303 14 17 73
    ([0, 1, 2, 3].map (rigidG 15 (-17) 1)) 4 4738 4781 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
