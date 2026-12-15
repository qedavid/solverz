module

public import SignedDifferenceSets.OddFibreRows.Part04

/-!
# Rows with U = C₂ closed by lifted lists, part 05

N21547: no channel of order 2 (`not_hasSDS_of_noTwistRow`); its channel list on `Grp [143]`
(`n = 144`, `x ↦ 16x`, sum `12`) is N21545's (`n21545Lx_complete`, part 04). R93, Angle 1.
-/

@[expose] public section

namespace SignedDifferenceSets.OddFibreRows

open CosetSearch QuotLift OddFibre

/-- N21547 SDS(286,216,72,[286]): no channel of order 2 on `Grp [143]` fixed by `x ↦ 16x`. -/
theorem n21547_not_hasSDS : ¬ HasSDS (ZMod 286) 216 72 :=
  not_hasSDS_of_noTwistRow (ms := [286]) (ds := [143]) (as := [1])
    (us := [143]) (k := 216) (n := 144) (t := 16) (r := 12)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) n21545Lx_complete _

end SignedDifferenceSets.OddFibreRows
