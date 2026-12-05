module

public import SignedDifferenceSets.RuleQ2Rows.Part11.Data

/-!
# N53308 for Rule Q2 (R88): `zCheckAt` for first values, chunk 9
-/

@[expose] public section

-- one kernel check at a time
set_option Elab.async false

namespace SignedDifferenceSets.RuleQ2Rows

open RuleQ

theorem n53308_z_p28_m28 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      28 (-28) = true := by
  decide +kernel

theorem n53308_z_p28_p29 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      28 29 = true := by
  decide +kernel

theorem n53308_z_p28_m29 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      28 (-29) = true := by
  decide +kernel

theorem n53308_z_p28_p30 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      28 30 = true := by
  decide +kernel

theorem n53308_z_p28_m30 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      28 (-30) = true := by
  decide +kernel

end SignedDifferenceSets.RuleQ2Rows
