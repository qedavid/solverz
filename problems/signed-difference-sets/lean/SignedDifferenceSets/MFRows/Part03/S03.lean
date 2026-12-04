module

public import SignedDifferenceSets.MultiplierPartial

/-!
# Slices 60–79 of `SignedDifferenceSets.MFRows.Part03`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.MFRows

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n11930_slice60 : cosetSlice [221] 1 125 25 5 75 6 387 388 = true := by
  decide +kernel

theorem n11930_slice61 : cosetSlice [221] 1 125 25 5 75 6 388 390 = true := by
  decide +kernel

theorem n11930_slice62 : cosetSlice [221] 1 125 25 5 75 6 390 393 = true := by
  decide +kernel

theorem n11930_slice63 : cosetSlice [221] 1 125 25 5 75 6 393 394 = true := by
  decide +kernel

theorem n11930_slice64 : cosetSlice [221] 1 125 25 5 75 6 394 395 = true := by
  decide +kernel

theorem n11930_slice65 : cosetSlice [221] 1 125 25 5 75 6 395 396 = true := by
  decide +kernel

theorem n11930_slice66 : cosetSlice [221] 1 125 25 5 75 6 396 397 = true := by
  decide +kernel

theorem n11930_slice67 : cosetSlice [221] 1 125 25 5 75 6 397 402 = true := by
  decide +kernel

theorem n11930_slice68 : cosetSlice [221] 1 125 25 5 75 6 402 409 = true := by
  decide +kernel

theorem n11930_slice69 : cosetSlice [221] 1 125 25 5 75 6 409 411 = true := by
  decide +kernel

theorem n11930_slice70 : cosetSlice [221] 1 125 25 5 75 6 411 412 = true := by
  decide +kernel

theorem n11930_slice71 : cosetSlice [221] 1 125 25 5 75 6 412 413 = true := by
  decide +kernel

theorem n11930_slice72 : cosetSlice [221] 1 125 25 5 75 6 413 414 = true := by
  decide +kernel

theorem n11930_slice73 : cosetSlice [221] 1 125 25 5 75 6 414 418 = true := by
  decide +kernel

theorem n11930_slice74 : cosetSlice [221] 1 125 25 5 75 6 418 419 = true := by
  decide +kernel

theorem n11930_slice75 : cosetSlice [221] 1 125 25 5 75 6 419 420 = true := by
  decide +kernel

theorem n11930_slice76 : cosetSlice [221] 1 125 25 5 75 6 420 422 = true := by
  decide +kernel

theorem n11930_slice77 : cosetSlice [221] 1 125 25 5 75 6 422 431 = true := by
  decide +kernel

theorem n11930_slice78 : cosetSlice [221] 1 125 25 5 75 6 431 440 = true := by
  decide +kernel

theorem n11930_slice79 : cosetSlice [221] 1 125 25 5 75 6 440 451 = true := by
  decide +kernel

end SignedDifferenceSets.MFRows
