module

public import SignedDifferenceSets.RigidLift

/-!
# Tests for RL (`Rigid.lean`, `LiftFibre.lean`, `RigidLift.lean`)

The `exists` control N31, (20, 11, 2) in C₂₀ (`n = 9`, `q = 3`, self-conjugate mod 10), meets
`RigidRow` with `H̃ = ZMod 20` and `H = ZMod 10`; of its two jobs (fixed points `0` and `5` of
`x ↦ 3x`, sign `−1`), the one at `5` finds the set's lift, so the rule does not kill the row. A job
list missing a fixed point is refused by `rigidCover`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.RigidLift

open LiftFibre

set_option maxRecDepth 100000

example : RigidRow [20] [20] [10] 2 1 11 2 3 3 7 := by decide +kernel

example : rigidCover [10] 3 3 7 [(0, 1, -3), (5, 1, -3)] = true := by decide +kernel

/-- A missing fixed point is refused. -/
example : rigidCover [10] 3 3 7 [(0, 1, -3)] = false := by decide +kernel

/-- The job at `0` is empty (tracking one fibre per orbit of `x ↦ 3x` on `ZMod 10`). -/
example :
    fibRow [20] [10] [0, 5, 1, 2] 1 11 2 3 7 ([0, 5, 1, 2].map (rigidG 1 (-3) 0)) = true := by
  decide +kernel

/-- The job at `5` finds N31's lift: no kill. -/
example :
    fibRow [20] [10] [0, 5, 1, 2] 1 11 2 3 7 ([0, 5, 1, 2].map (rigidG 1 (-3) 5)) = false := by
  decide +kernel

/-- Tracking every fibre gives the same verdicts. -/
example : fibRow [20] [10] (List.range 10) 1 11 2 3 7 ((List.range 10).map (rigidG 1 (-3) 0)) =
    true := by
  decide +kernel

end SignedDifferenceSets.Tests.RigidLift
