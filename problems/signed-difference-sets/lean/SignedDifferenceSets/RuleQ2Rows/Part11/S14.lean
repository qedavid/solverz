module

public import SignedDifferenceSets.RuleQ2Rows.Part11.Data

/-!
# N53308 for Rule Q2 (R88): `zCheckAt` for first values, chunk 14
-/

@[expose] public section

-- one kernel check at a time
set_option Elab.async false

namespace SignedDifferenceSets.RuleQ2Rows

open RuleQ

theorem n53308_z_p31_p24 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      31 24 = true := by
  decide +kernel

theorem n53308_z_p31_m24 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      31 (-24) = true := by
  decide +kernel

theorem n53308_z_p31_p25 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      31 25 = true := by
  decide +kernel

theorem n53308_z_p31_m25 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      31 (-25) = true := by
  decide +kernel

theorem n53308_z_p31_p26 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      31 26 = true := by
  decide +kernel

theorem n53308_z_p31_m26 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      31 (-26) = true := by
  decide +kernel

theorem n53308_z_p31_p27 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      31 27 = true := by
  decide +kernel

theorem n53308_z_p31_m27 :
    zCheckAt2 87 5 233 52 (n53308G0 :: n53308G1 :: n53308Gr) 151 192 41 1689 84 1690
      31 (-27) = true := by
  decide +kernel

end SignedDifferenceSets.RuleQ2Rows
