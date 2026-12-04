module

public import SignedDifferenceSets.RuleQ2Rows.Part08.Data

/-!
# N53303 for Rule Q2 (R88): `zCheckAt` for first values, chunk 15
-/

@[expose] public section

-- one kernel check at a time
set_option Elab.async false

namespace SignedDifferenceSets.RuleQ2Rows

open RuleQ

theorem n53303_z_p30_p34 :
    zCheckAt2 87 5 225 44 (n53303G0 :: n53303G1 :: n53303Gr) 139 182 43 1457 88 1458
      30 34 = true := by
  decide +kernel

end SignedDifferenceSets.RuleQ2Rows
