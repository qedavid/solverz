module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 20–27 of `SignedDifferenceSets.RigidRows.Part01`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n50514_job0_slice7 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 27 29 = true := by
  decide +kernel

theorem n50514_job0_slice8 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 29 30 = true := by
  decide +kernel

theorem n50514_job0_slice9 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 30 33 = true := by
  decide +kernel

theorem n50514_job0_slice10 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 33 39 = true := by
  decide +kernel

theorem n50514_job0_slice11 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 39 43 = true := by
  decide +kernel

theorem n50514_job0_slice12 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 43 46 = true := by
  decide +kernel

theorem n50514_job0_slice13 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 46 50 = true := by
  decide +kernel

theorem n50514_job0_slice14 : fibSlice [1, 85] [1, 17] [0, 1] 5 184 63 11 164
    ([0, 1].map (rigidG 9 11 0)) 3 50 56 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
