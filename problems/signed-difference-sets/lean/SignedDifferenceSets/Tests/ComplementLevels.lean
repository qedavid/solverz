module

public import SignedDifferenceSets.ComplementLevels

/-!
# Tests for `ComplementLevels.lean`

`cplDataG2 = cplDataG` is a theorem (`cplDataG2_eq`). `exists` controls: the Fano plane and
Singer (13, 4, 1) are found by the search on `cplDataG2`'s data; an order that is not a
permutation of the class roots fails the prechecks.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.ComplementLevels

open CplSearch

set_option maxRecDepth 100000

/-- `exists` controls: the search from the root finds the Fano plane and Singer (13, 4, 1). -/
theorem fano_found : goRoot (cplDataG2 [7] 3 1 2 3 [1, 3, 0]) [] = false := by decide +kernel

theorem singer13_found : goRoot (cplDataG2 [13] 4 1 3 4 [1, 2, 4, 7, 0]) [] = false := by
  decide +kernel

/-- An order missing a class root fails the prechecks. -/
theorem bad_ord : (cplDataG2 [13] 4 1 3 4 [1, 2, 4]).1 = false := by decide +kernel

end SignedDifferenceSets.Tests.ComplementLevels
