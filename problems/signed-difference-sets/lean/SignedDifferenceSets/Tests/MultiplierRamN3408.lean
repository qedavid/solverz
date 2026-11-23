module

public import SignedDifferenceSets.MultiplierRam
public import SignedDifferenceSets.ComplementLevels

/-!
# The N3408 control for RM (`MultiplierRam.lean`, `ComplementLevels.lean`)

N3408, SDS(126, 96, 32) on `ZMod 126` (`exists`; R89: 24 sets fixed by `T`). Its RM hypotheses
hold, so only the complement exhaust stands between it and a (false) kill. The exhaust does not
cut a known set: the class values `X = 1 − D` of an SDS fixed by `t = 65` (found by
`scratch/w19/rm2/find3408.py`, checked there as an SDS) form a full path on which `goRoot` is
`false`, so no split tree's slice containing it can be certified. Changing one value is refused.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.MultiplierRamN3408

open RM CplSearch

set_option maxRecDepth 100000

/-- N3408's RM hypotheses hold. -/
theorem n3408_hyps : RMHyps [126] 96 32 2 6 1 63 1 2 0 0 2 65 64 := by decide +kernel

/-- The class order of N3408's exhaust. -/
def n3408D : Bool × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ) :=
  cplDataG2 [126] 96 32 65 64
    [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 22, 23, 26, 30, 31, 46, 62, 9, 18, 27, 54,
      21, 42, 0, 63]

theorem n3408_pre : n3408D.1 = true := by decide +kernel

/-- `exists` control: the path of a known set is not cut. -/
theorem n3408_found :
    goRoot n3408D [2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 2, 0] =
      false := by
  decide +kernel

/-- Broken: the last value changed from `0` to `1`. -/
theorem n3408_broken :
    goRoot n3408D [2, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 2, 1] =
      true := by
  decide +kernel

end SignedDifferenceSets.Tests.MultiplierRamN3408
