module

public import SignedDifferenceSets.MultiplierPartial

/-!
# Slices 80–96 of `SignedDifferenceSets.MFRows.Part03`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.MFRows

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n11930_slice80 : cosetSlice [221] 1 125 25 5 75 6 451 456 = true := by
  decide +kernel

theorem n11930_slice81 : cosetSlice [221] 1 125 25 5 75 6 456 457 = true := by
  decide +kernel

theorem n11930_slice82 : cosetSlice [221] 1 125 25 5 75 6 457 458 = true := by
  decide +kernel

theorem n11930_slice83 : cosetSlice [221] 1 125 25 5 75 6 458 459 = true := by
  decide +kernel

theorem n11930_slice84 : cosetSlice [221] 1 125 25 5 75 6 459 460 = true := by
  decide +kernel

theorem n11930_slice85 : cosetSlice [221] 1 125 25 5 75 6 460 464 = true := by
  decide +kernel

theorem n11930_slice86 : cosetSlice [221] 1 125 25 5 75 6 464 465 = true := by
  decide +kernel

theorem n11930_slice87 : cosetSlice [221] 1 125 25 5 75 6 465 466 = true := by
  decide +kernel

theorem n11930_slice88 : cosetSlice [221] 1 125 25 5 75 6 466 468 = true := by
  decide +kernel

theorem n11930_slice89 : cosetSlice [221] 1 125 25 5 75 6 468 473 = true := by
  decide +kernel

theorem n11930_slice90 : cosetSlice [221] 1 125 25 5 75 6 473 481 = true := by
  decide +kernel

theorem n11930_slice91 : cosetSlice [221] 1 125 25 5 75 6 481 482 = true := by
  decide +kernel

theorem n11930_slice92 : cosetSlice [221] 1 125 25 5 75 6 482 483 = true := by
  decide +kernel

theorem n11930_slice93 : cosetSlice [221] 1 125 25 5 75 6 483 485 = true := by
  decide +kernel

theorem n11930_slice94 : cosetSlice [221] 1 125 25 5 75 6 485 489 = true := by
  decide +kernel

theorem n11930_slice95 : cosetSlice [221] 1 125 25 5 75 6 489 492 = true := by
  decide +kernel

theorem n11930_slice96 : cosetSlice [221] 1 125 25 5 75 6 492 496 = true := by
  decide +kernel

end SignedDifferenceSets.MFRows
