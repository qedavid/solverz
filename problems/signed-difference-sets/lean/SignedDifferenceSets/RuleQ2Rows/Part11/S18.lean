module

public import SignedDifferenceSets.RuleQ2Rows.Part11.Data

/-!
# N53308 for Rule Q2 (R88): `zCheckAt` for first values, chunk 18
-/

@[expose] public section

-- one kernel check at a time
set_option Elab.async false

namespace SignedDifferenceSets.RuleQ2Rows

open RuleQ

theorem n53308_z_p40_p24 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      40 24 = true := by
  decide +kernel

theorem n53308_z_p40_m24 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      40 (-24) = true := by
  decide +kernel

theorem n53308_z_p40_p25 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      40 25 = true := by
  decide +kernel

theorem n53308_z_p40_m25 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      40 (-25) = true := by
  decide +kernel

theorem n53308_z_p40_p26 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      40 26 = true := by
  decide +kernel

theorem n53308_z_p40_m26 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      40 (-26) = true := by
  decide +kernel

theorem n53308_z_p40_p27 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      40 27 = true := by
  decide +kernel

theorem n53308_z_p40_m27 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      40 (-27) = true := by
  decide +kernel

end SignedDifferenceSets.RuleQ2Rows
