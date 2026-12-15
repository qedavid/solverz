module

public import SignedDifferenceSets.DefectOrbit

/-!
# Tests for the orbit exhaust after the multiplier defect

N30, (20, 11, 2) on `Z₂ × Z₁₀` (E10: none), lies in A2's domain (`20 − 14 + 2 < 9`): A2 with
`t = 3` and the orbit exhaust close it. O95, (20, 11, 2) on `Z₂₀`, exists: the exhaust must fail.
-/

namespace SignedDifferenceSets

example : ¬ HasSDS (ZMod 2 × ZMod 10) 11 2 :=
  not_hasSDS_of_defectOrbitRow (ms := [2, 10]) (t := 3) (e := 2) (m4 := 1) (s := 7)
    (by decide +kernel) _

example : ¬ DefectOrbitRow [20] 11 2 3 2 1 7 := by decide +kernel

end SignedDifferenceSets
