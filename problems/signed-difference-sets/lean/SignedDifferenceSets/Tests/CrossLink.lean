module

public import SignedDifferenceSets.CrossLink

/-!
# Tests of the cross-link (`CrossLink`)

The stored set O39 (300, 55, 6) with a multiplier `t` fixing a proper
subgroup: `LinkRow` fails (the search finds their own class values; the mirror
`solver/crosslinkrows.py` reports `found`). A killed row (N2834) with a dropped class, a wrong
coset modulus, or `t ∉ us` is refused; the row itself passes (`n2834_ok`).
-/

@[expose] public section

namespace SignedDifferenceSets.CrossLinkTests

open CrossLink

/-- O39 with `t = 49`: the search finds a solution (mirror: empty, found, empty, found, empty,
    found, empty, found). -/
theorem o39_spared : ¬ LinkRow [300] 55 6 49 7 43 2 25 [49, 7]
    [[25, 175], [75, 225], [125, 275], [0], [50], [100], [150], [200], [250]]
    [⟨[4], 2, [(7, 1)]⟩, ⟨[50], 0, [(7, 2)]⟩] [25, 50, 75, 100, 125, 150, 175, 200, 225, 250,
    275] := by
  decide +kernel

/-- N2834 passes. -/
theorem n2834_ok : LinkRow [3, 39] 33 8 25 5 31 2 13 [25, 5]
    [[13, 26], [39, 78], [52, 104], [65, 91], [0]]
    [⟨[3, 3], 2, [(5, 1)]⟩, ⟨[1, 13], 0, [(5, 2)]⟩] [13, 26, 39, 52, 65, 78, 91, 104] := by
  decide +kernel

/-- A dropped class is refused. -/
theorem broken_class : ¬ LinkRow [3, 39] 33 8 25 5 31 2 13 [25, 5]
    [[13, 26], [39, 78], [52, 104], [65, 91]]
    [⟨[3, 3], 2, [(5, 1)]⟩, ⟨[1, 13], 0, [(5, 2)]⟩] [13, 26, 39, 52, 65, 78, 91, 104] := by
  decide +kernel

/-- A wrong coset modulus is refused. -/
theorem broken_modulus : ¬ LinkRow [3, 39] 33 8 25 5 31 2 13 [25, 5]
    [[13, 26], [39, 78], [52, 104], [65, 91], [0]]
    [⟨[3, 3], 5, [(5, 1)]⟩, ⟨[1, 13], 0, [(5, 2)]⟩] [13, 26, 39, 52, 65, 78, 91, 104] := by
  decide +kernel

/-- `t ∉ us` is refused. -/
theorem broken_t : ¬ LinkRow [3, 39] 33 8 25 5 31 2 13 [5]
    [[13, 26], [39, 78], [52, 104], [65, 91], [0]]
    [⟨[3, 3], 2, [(5, 1)]⟩, ⟨[1, 13], 0, [(5, 2)]⟩] [13, 26, 39, 52, 65, 78, 91, 104] := by
  decide +kernel

end SignedDifferenceSets.CrossLinkTests
