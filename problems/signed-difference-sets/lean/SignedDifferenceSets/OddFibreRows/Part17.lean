module

public import SignedDifferenceSets.OddFibreRows.Part09

/-!
# Rows with U = C₂ closed by lifted lists, part 17

N19292: no channel of order 2 (`not_hasSDS_of_noTwistRow`); its channel list on `Grp [3, 45]`
(`n = 64`, `x ↦ 2x`, sum `8`) is N19397's (`n19397Lx_complete`, part 09). R93, Angle 1.
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

/-- N19292 SDS(270,78,14,[3,90]): no channel of order 2 on `Grp [3, 45]` fixed by `x ↦ 2x`. -/
theorem n19292_not_hasSDS : ¬ HasSDS (ZMod 3 × ZMod 90) 78 14 :=
  not_hasSDS_of_noTwistRow (ms := [3, 90]) (ds := [3, 45]) (as := [0, 1])
    (us := [0, 45]) (k := 78) (n := 64) (t := 2) (r := 8)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) n19397Lx_complete _

end SignedDifferenceSets.OddFibreRows
