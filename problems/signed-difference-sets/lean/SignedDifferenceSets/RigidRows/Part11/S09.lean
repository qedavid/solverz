module

public import SignedDifferenceSets.RigidLift

/-!
# Slices 180–185 of `SignedDifferenceSets.RigidRows.Part11`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.RigidRows

open LiftFibre

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n48649_job1_slice88 : fibSlice [52] [26] [0, 1, 2, 4, 5, 13] 8 319 30 17 113
    ([0, 1, 2, 4, 5, 13].map (rigidG 5 (-17) 13)) 4 679 681 = true := by
  decide +kernel

theorem n48649_job1_slice89 : fibSlice [52] [26] [0, 1, 2, 4, 5, 13] 8 319 30 17 113
    ([0, 1, 2, 4, 5, 13].map (rigidG 5 (-17) 13)) 4 681 690 = true := by
  decide +kernel

theorem n48649_job1_slice90 : fibSlice [52] [26] [0, 1, 2, 4, 5, 13] 8 319 30 17 113
    ([0, 1, 2, 4, 5, 13].map (rigidG 5 (-17) 13)) 4 690 692 = true := by
  decide +kernel

theorem n48649_job1_slice91 : fibSlice [52] [26] [0, 1, 2, 4, 5, 13] 8 319 30 17 113
    ([0, 1, 2, 4, 5, 13].map (rigidG 5 (-17) 13)) 4 692 702 = true := by
  decide +kernel

theorem n48649_job1_slice92 : fibSlice [52] [26] [0, 1, 2, 4, 5, 13] 8 319 30 17 113
    ([0, 1, 2, 4, 5, 13].map (rigidG 5 (-17) 13)) 4 702 748 = true := by
  decide +kernel

theorem n48649_job1_slice93 : fibSlice [52] [26] [0, 1, 2, 4, 5, 13] 8 319 30 17 113
    ([0, 1, 2, 4, 5, 13].map (rigidG 5 (-17) 13)) 4 748 808 = true := by
  decide +kernel

end SignedDifferenceSets.RigidRows
