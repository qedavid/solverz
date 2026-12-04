module

public import SignedDifferenceSets.MultiplierPartial

/-!
# Slices 100–107 of `SignedDifferenceSets.MFRows.Part04`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.MFRows

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n55154_slice100 : cosetSlice [221] 2 298 198 5 296 6 468 473 = true := by
  decide +kernel

theorem n55154_slice101 : cosetSlice [221] 2 298 198 5 296 6 473 481 = true := by
  decide +kernel

theorem n55154_slice102 : cosetSlice [221] 2 298 198 5 296 6 481 482 = true := by
  decide +kernel

theorem n55154_slice103 : cosetSlice [221] 2 298 198 5 296 6 482 483 = true := by
  decide +kernel

theorem n55154_slice104 : cosetSlice [221] 2 298 198 5 296 6 483 485 = true := by
  decide +kernel

theorem n55154_slice105 : cosetSlice [221] 2 298 198 5 296 6 485 488 = true := by
  decide +kernel

theorem n55154_slice106 : cosetSlice [221] 2 298 198 5 296 6 488 492 = true := by
  decide +kernel

theorem n55154_slice107 : cosetSlice [221] 2 298 198 5 296 6 492 496 = true := by
  decide +kernel

end SignedDifferenceSets.MFRows
