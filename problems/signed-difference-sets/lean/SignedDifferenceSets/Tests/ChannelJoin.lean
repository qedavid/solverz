module

public import SignedDifferenceSets.ChannelJoin

/-!
# Tests of the join for `|U| = 2`

`exists` control O61, N236 (42, 18, 2) in `C₄₂` (`U = C₂`, `V = C₂₁`, `x ↦ 2x`): the complete
lists of fixed contractions (`s = 10`) and fixed channels (`(16, 0)`, `s₂ = 4`) pass
`cosetListCheck`, a list missing an entry is refused, and `join1` finds a pair (O61 itself), so it
does not kill the row.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.ChannelJoin

open CosetSearch

/-- O61's fixed contractions on `C₂₁` (shifted class values). -/
def o61Lc : List (List ℕ) :=
  [[2, 2, 2, 4, 4, 2], [2, 2, 4, 2, 4, 2], [2, 3, 2, 4, 1, 2], [3, 2, 4, 2, 1, 2]]

/-- O61's fixed channels of order 2 on `C₂₁`. -/
def o61Lx : List (List ℕ) :=
  [[1, 3, 2, 3, 2, 3], [2, 2, 1, 4, 2, 3], [2, 2, 2, 4, 2, 0], [2, 2, 4, 1, 2, 3],
    [2, 2, 4, 2, 2, 0], [3, 1, 3, 2, 2, 3]]

example : onGrp [21] (fun v add => cosetListCheck v add 2 18 2 2 10 o61Lc) = true := by
  decide +kernel

example : onGrp [21] (fun v add => cosetListCheck v add 2 16 0 2 4 o61Lx) = true := by
  decide +kernel

-- A list missing an entry is refused.
example : onGrp [21] (fun v add => cosetListCheck v add 2 18 2 2 10 o61Lc.tail) = false := by
  decide +kernel

example : onGrp [21] (fun v add => cosetListCheck v add 2 16 0 2 4 o61Lx.dropLast) = false := by
  decide +kernel

-- `exists` control: the join pairs O61's contraction and channel up.
example : onGrp [21] (fun v add => join1 v add 2 2 18 o61Lc o61Lx) = false := by
  decide +kernel

-- The column test: `(c ± X)/2 ∈ {0, ±1}`.
example : colOK 1 1 = true ∧ colOK 2 0 = true ∧ colOK 1 0 = false ∧ colOK 2 2 = false := by
  decide

end SignedDifferenceSets.Tests.ChannelJoin
