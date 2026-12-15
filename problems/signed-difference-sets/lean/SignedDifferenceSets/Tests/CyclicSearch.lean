module

public import SignedDifferenceSets.CyclicSearch

/-!
# Tests of the spectral decision on a cyclic group (`CyclicSearch`)

A kill as the rows state it; controls on rows with a known SDS (the row hypotheses hold and the
search finds a survivor, so it is not vacuous): N8 (one ramified level) and N31 (five levels, both
signs, normalised at `d₀ = 5`); broken certificates the row hypotheses refuse.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.CyclicSearch

open SignedDifferenceSets.CyclicSearch

/-- N204, (39, 17, 4) in C₃₉, `n = 13`: levels 3 (no descent), 13 (`t = 2`, normalised) and 39
(`t = 7`); no choice survives. -/
example : ¬ HasSDS (ZMod 39) 17 4 :=
  not_hasSDS_of_cycSearch (v := 39) (k := 17) (lam := 4) (s := 13) (d0 := 13)
    (levels := [(3, 1), (13, 2), (39, 7)]) (by decide +kernel) (by decide +kernel) _

-- Control: N8 exists ((13, 12, −1) in C₁₃, Paley, `n = 13`): one level, `t = 2`.
example : CycRow 13 12 (-1) 0 13 [(13, 2)] := by decide +kernel

example : cycSearch 13 12 (-1) 0 13 [(13, 2)] = false := by decide +kernel

-- Control: N31 exists ((20, 11, 2) in C₂₀, `n = 9`): five levels, normalised at 5.
example : CycRow 20 11 2 7 5 [(2, 1), (4, 3), (5, 2), (10, 3), (20, 3)] := by decide +kernel

example : cycSearch 20 11 2 7 5 [(2, 1), (4, 3), (5, 2), (10, 3), (20, 3)] = false := by
  decide +kernel

-- Broken certificates for N204: `t = 2` at level 3 (13 ≡ 1 mod 3, so only `t ≡ 1`), the level 3
-- left out, `s = 12` misses C1, normalising at 39 where `t − 1 = 6` is not a unit.
example : ¬ CycRow 39 17 4 13 13 [(3, 2), (13, 2), (39, 7)] := by decide +kernel

example : ¬ CycRow 39 17 4 13 13 [(13, 2), (39, 7)] := by decide +kernel

example : ¬ CycRow 39 17 4 12 13 [(3, 1), (13, 2), (39, 7)] := by decide +kernel

example : ¬ CycRow 39 17 4 13 39 [(3, 1), (13, 2), (39, 7)] := by decide +kernel

end SignedDifferenceSets.Tests.CyclicSearch
