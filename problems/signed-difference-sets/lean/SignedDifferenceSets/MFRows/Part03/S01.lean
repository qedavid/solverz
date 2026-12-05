module

public import SignedDifferenceSets.MultiplierPartial

/-!
# Slices 20–39 of `SignedDifferenceSets.MFRows.Part03`

Moved out of the part so one module holds at most 20 kernel searches (generated).
-/

@[expose] public section

namespace SignedDifferenceSets.MFRows

set_option maxRecDepth 100000

-- one kernel check at a time
set_option Elab.async false

theorem n11930_slice20 : cosetSlice [221] 1 125 25 5 75 6 219 221 = true := by
  decide +kernel

theorem n11930_slice21 : cosetSlice [221] 1 125 25 5 75 6 221 222 = true := by
  decide +kernel

theorem n11930_slice22 : cosetSlice [221] 1 125 25 5 75 6 222 224 = true := by
  decide +kernel

theorem n11930_slice23 : cosetSlice [221] 1 125 25 5 75 6 224 227 = true := by
  decide +kernel

theorem n11930_slice24 : cosetSlice [221] 1 125 25 5 75 6 227 228 = true := by
  decide +kernel

theorem n11930_slice25 : cosetSlice [221] 1 125 25 5 75 6 228 229 = true := by
  decide +kernel

theorem n11930_slice26 : cosetSlice [221] 1 125 25 5 75 6 229 230 = true := by
  decide +kernel

theorem n11930_slice27 : cosetSlice [221] 1 125 25 5 75 6 230 231 = true := by
  decide +kernel

theorem n11930_slice28 : cosetSlice [221] 1 125 25 5 75 6 231 242 = true := by
  decide +kernel

theorem n11930_slice29 : cosetSlice [221] 1 125 25 5 75 6 242 250 = true := by
  decide +kernel

theorem n11930_slice30 : cosetSlice [221] 1 125 25 5 75 6 250 259 = true := by
  decide +kernel

theorem n11930_slice31 : cosetSlice [221] 1 125 25 5 75 6 259 264 = true := by
  decide +kernel

theorem n11930_slice32 : cosetSlice [221] 1 125 25 5 75 6 264 265 = true := by
  decide +kernel

theorem n11930_slice33 : cosetSlice [221] 1 125 25 5 75 6 265 267 = true := by
  decide +kernel

theorem n11930_slice34 : cosetSlice [221] 1 125 25 5 75 6 267 268 = true := by
  decide +kernel

theorem n11930_slice35 : cosetSlice [221] 1 125 25 5 75 6 268 270 = true := by
  decide +kernel

theorem n11930_slice36 : cosetSlice [221] 1 125 25 5 75 6 270 273 = true := by
  decide +kernel

theorem n11930_slice37 : cosetSlice [221] 1 125 25 5 75 6 273 274 = true := by
  decide +kernel

theorem n11930_slice38 : cosetSlice [221] 1 125 25 5 75 6 274 275 = true := by
  decide +kernel

theorem n11930_slice39 : cosetSlice [221] 1 125 25 5 75 6 275 276 = true := by
  decide +kernel

end SignedDifferenceSets.MFRows
