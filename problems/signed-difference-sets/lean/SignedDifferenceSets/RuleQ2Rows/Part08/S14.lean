module

public import SignedDifferenceSets.RuleQ2Rows.Part08.Data

/-!
# N53303 for Rule Q2 (R88): `zCheckAt` for first values, chunk 14
-/

@[expose] public section

-- one kernel check at a time
set_option Elab.async false

namespace SignedDifferenceSets.RuleQ2Rows

open RuleQ

theorem n53303_z_p30_m30 :
    zCheckAt2 87 5 225 44 (n53303G0 :: n53303G1 :: n53303Gr) 139 182 43 1457 88 1458
      30 (-30) = true := by
  decide +kernel

theorem n53303_z_p30_p31 :
    zCheckAt2 87 5 225 44 (n53303G0 :: n53303G1 :: n53303Gr) 139 182 43 1457 88 1458
      30 31 = true := by
  decide +kernel

theorem n53303_z_p30_m31 :
    zCheckAt2 87 5 225 44 (n53303G0 :: n53303G1 :: n53303Gr) 139 182 43 1457 88 1458
      30 (-31) = true := by
  decide +kernel

theorem n53303_z_p30_p32 :
    zCheckAt2 87 5 225 44 (n53303G0 :: n53303G1 :: n53303Gr) 139 182 43 1457 88 1458
      30 32 = true := by
  decide +kernel

theorem n53303_z_p30_m32 :
    zCheckAt2 87 5 225 44 (n53303G0 :: n53303G1 :: n53303Gr) 139 182 43 1457 88 1458
      30 (-32) = true := by
  decide +kernel

theorem n53303_z_p30_p33 :
    zCheckAt2 87 5 225 44 (n53303G0 :: n53303G1 :: n53303Gr) 139 182 43 1457 88 1458
      30 33 = true := by
  decide +kernel

theorem n53303_z_p30_m33 :
    zCheckAt2 87 5 225 44 (n53303G0 :: n53303G1 :: n53303Gr) 139 182 43 1457 88 1458
      30 (-33) = true := by
  decide +kernel

end SignedDifferenceSets.RuleQ2Rows
