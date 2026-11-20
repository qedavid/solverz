module

public import SignedDifferenceSets.MultiplierPartial

/-!
# Slices 40–59 of `SignedDifferenceSets.MFRows.Part03`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.MFRows

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n11930_slice40 : cosetSlice [221] 1 125 25 5 75 6 276 277 = true := by
  decide +kernel

theorem n11930_slice41 : cosetSlice [221] 1 125 25 5 75 6 277 282 = true := by
  decide +kernel

theorem n11930_slice42 : cosetSlice [221] 1 125 25 5 75 6 282 289 = true := by
  decide +kernel

theorem n11930_slice43 : cosetSlice [221] 1 125 25 5 75 6 289 291 = true := by
  decide +kernel

theorem n11930_slice44 : cosetSlice [221] 1 125 25 5 75 6 291 292 = true := by
  decide +kernel

theorem n11930_slice45 : cosetSlice [221] 1 125 25 5 75 6 292 293 = true := by
  decide +kernel

theorem n11930_slice46 : cosetSlice [221] 1 125 25 5 75 6 293 294 = true := by
  decide +kernel

theorem n11930_slice47 : cosetSlice [221] 1 125 25 5 75 6 294 298 = true := by
  decide +kernel

theorem n11930_slice48 : cosetSlice [221] 1 125 25 5 75 6 298 299 = true := by
  decide +kernel

theorem n11930_slice49 : cosetSlice [221] 1 125 25 5 75 6 299 300 = true := by
  decide +kernel

theorem n11930_slice50 : cosetSlice [221] 1 125 25 5 75 6 300 302 = true := by
  decide +kernel

theorem n11930_slice51 : cosetSlice [221] 1 125 25 5 75 6 302 319 = true := by
  decide +kernel

theorem n11930_slice52 : cosetSlice [221] 1 125 25 5 75 6 319 328 = true := by
  decide +kernel

theorem n11930_slice53 : cosetSlice [221] 1 125 25 5 75 6 328 342 = true := by
  decide +kernel

theorem n11930_slice54 : cosetSlice [221] 1 125 25 5 75 6 342 360 = true := by
  decide +kernel

theorem n11930_slice55 : cosetSlice [221] 1 125 25 5 75 6 360 368 = true := by
  decide +kernel

theorem n11930_slice56 : cosetSlice [221] 1 125 25 5 75 6 368 378 = true := by
  decide +kernel

theorem n11930_slice57 : cosetSlice [221] 1 125 25 5 75 6 378 384 = true := by
  decide +kernel

theorem n11930_slice58 : cosetSlice [221] 1 125 25 5 75 6 384 385 = true := by
  decide +kernel

theorem n11930_slice59 : cosetSlice [221] 1 125 25 5 75 6 385 387 = true := by
  decide +kernel

end SignedDifferenceSets.MFRows
