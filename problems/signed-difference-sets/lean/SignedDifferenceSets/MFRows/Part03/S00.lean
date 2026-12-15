module

public import SignedDifferenceSets.MultiplierPartial

/-!
# Slices 0–19 of `SignedDifferenceSets.MFRows.Part03`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.MFRows

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n11930_slice0 : cosetSlice [221] 1 125 25 5 75 6 0 42 = true := by
  decide +kernel

theorem n11930_slice1 : cosetSlice [221] 1 125 25 5 75 6 42 55 = true := by
  decide +kernel

theorem n11930_slice2 : cosetSlice [221] 1 125 25 5 75 6 55 79 = true := by
  decide +kernel

theorem n11930_slice3 : cosetSlice [221] 1 125 25 5 75 6 79 88 = true := by
  decide +kernel

theorem n11930_slice4 : cosetSlice [221] 1 125 25 5 75 6 88 102 = true := by
  decide +kernel

theorem n11930_slice5 : cosetSlice [221] 1 125 25 5 75 6 102 128 = true := by
  decide +kernel

theorem n11930_slice6 : cosetSlice [221] 1 125 25 5 75 6 128 138 = true := by
  decide +kernel

theorem n11930_slice7 : cosetSlice [221] 1 125 25 5 75 6 138 151 = true := by
  decide +kernel

theorem n11930_slice8 : cosetSlice [221] 1 125 25 5 75 6 151 167 = true := by
  decide +kernel

theorem n11930_slice9 : cosetSlice [221] 1 125 25 5 75 6 167 178 = true := by
  decide +kernel

theorem n11930_slice10 : cosetSlice [221] 1 125 25 5 75 6 178 189 = true := by
  decide +kernel

theorem n11930_slice11 : cosetSlice [221] 1 125 25 5 75 6 189 195 = true := by
  decide +kernel

theorem n11930_slice12 : cosetSlice [221] 1 125 25 5 75 6 195 196 = true := by
  decide +kernel

theorem n11930_slice13 : cosetSlice [221] 1 125 25 5 75 6 196 199 = true := by
  decide +kernel

theorem n11930_slice14 : cosetSlice [221] 1 125 25 5 75 6 199 202 = true := by
  decide +kernel

theorem n11930_slice15 : cosetSlice [221] 1 125 25 5 75 6 202 204 = true := by
  decide +kernel

theorem n11930_slice16 : cosetSlice [221] 1 125 25 5 75 6 204 205 = true := by
  decide +kernel

theorem n11930_slice17 : cosetSlice [221] 1 125 25 5 75 6 205 209 = true := by
  decide +kernel

theorem n11930_slice18 : cosetSlice [221] 1 125 25 5 75 6 209 216 = true := by
  decide +kernel

theorem n11930_slice19 : cosetSlice [221] 1 125 25 5 75 6 216 219 = true := by
  decide +kernel

end SignedDifferenceSets.MFRows
