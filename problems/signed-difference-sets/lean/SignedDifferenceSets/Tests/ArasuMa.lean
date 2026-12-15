module

public import SignedDifferenceSets.ArasuMa

/-!
# Tests for `ArasuMa.lean`

Exists controls: the `X₀` search finds the flat vectors of CW(7, 4) on `ZMod 7` and CW(13, 9) on
`ZMod 13` (O447's `X₀` on `ZMod 91` is found by the same search in exploration, after about 1.6M
nodes: too many for a kernel test). Broken certificates (a `t` not `≡ 1 mod w`, a wrong `K`,
`b₀`, `t'`, `p`; a `λ` the count allows) are refused; N6452's and N60343's certificates hold.
-/

@[expose] public section

namespace SignedDifferenceSets.ArasuMa

set_option maxRecDepth 100000

-- Exists controls: known flat vectors with values in `0, ±1, ±2` are found.
example : x0Search 7 4 2 2 = false := by decide +kernel
example : x0Search 7 4 2 (-2) = false := by decide +kernel
example : x0Search 13 9 3 3 = false := by decide +kernel

-- N6452's certificate holds; broken ones are refused.
example : A1Row 165 84 3 81 3 55 4 56 56 55 1 9 := by decide +kernel
example : ¬ A1Row 165 84 3 81 3 55 4 2 83 55 1 9 := by decide +kernel
example : ¬ A1Row 165 84 3 81 3 55 4 56 56 56 1 9 := by decide +kernel
example : ¬ A1Row 165 84 3 81 3 55 4 56 56 55 2 9 := by decide +kernel
example : ¬ A1Row 165 84 3 81 3 55 4 56 1 55 1 9 := by decide +kernel
example : ¬ A1Row 165 84 3 81 5 33 4 56 56 55 1 9 := by decide +kernel

-- The count: N60343's certificate holds; with `λ ≥ 2 n − 2 w` (169 ≥ 158) it is refused.
example : A1CountRow 462 165 44 121 11 42 2 211 127 210 9 := by decide +kernel
example : ¬ A1CountRow 462 290 169 121 11 42 2 211 127 210 9 := by decide +kernel
example : ¬ A1CountRow 462 165 44 121 11 42 2 211 127 211 9 := by decide +kernel

end SignedDifferenceSets.ArasuMa
