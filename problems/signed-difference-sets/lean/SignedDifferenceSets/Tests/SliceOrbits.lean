module

public import SignedDifferenceSets.SliceOrbitsSplit

/-!
# Tests for rule T6 (`Ramified.lean`, `SliceOrbits.lean`, `SliceOrbitsSplit.lean`)

Controls: the known sets O108 (39, 30, 3) and O447 (273, 84, 3) (`p = 3`, `3² ∣ n`): with an
element of R's group (`u ≡ 1 (mod 3)`, `u ∈ ⟨3⟩` on `V`) the T6 search on their parameters
finds a leaf it cannot kill (`= false`), so it is not vacuous, and `RRow` refuses them.
N884 (69, 64, 25): the trivial `u = 1` (every cycle a point) does not kill it, `u = 4` does,
so the cycles carry the kill; the reach mask of `u = 4` on `V = ZMod 23` (cycles 1, 11, 11) has
the counts `(11, 0)`, `(12, 11)` and not `(5, 0)`. Broken rows are refused: `u ≢ 1 (mod p)`,
`u ∉ ⟨p⟩` on `V`, wrong `s`, wrong `f`. A slab covering `[0, 2m]` holds for N884.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.SliceOrbits

open SliceT

set_option maxRecDepth 100000

/-- O108's and O447's parameters: the search does not kill them. -/
example : rSearch [39] 3 13 30 3 1 12 16 = false := by decide +kernel

example : rSearch [273] 3 91 84 3 1 30 61 = false := by decide +kernel

/-- O108 and O447 have no row (`3² ∣ n`). -/
example : ¬ RRow [39] 3 13 30 3 1 1 12 16 1 := by decide +kernel

example : ¬ RRow [273] 3 91 84 3 1 1 30 61 1 := by decide +kernel

/-- N884: the row and its kill with `u = 4`; `u = 1` is a valid but useless multiplier. -/
example : RRow [69] 3 23 64 25 1 1 42 4 3 := by decide +kernel

example : rSearch [69] 3 23 64 25 1 42 4 = true := by decide +kernel

example : RRow [69] 3 23 64 25 1 1 42 1 0 := by decide +kernel

example : rSearch [69] 3 23 64 25 1 42 1 = false := by decide +kernel

/-- The reach mask of the cycles of `y ↦ 4 y` on `V ⊂ ZMod 69`. -/
example : (rMask [69] 4 23).testBit (11 * 24 + 0) = true := by decide +kernel

example : (rMask [69] 4 23).testBit (12 * 24 + 11) = true := by decide +kernel

example : (rMask [69] 4 23).testBit (5 * 24 + 0) = false := by decide +kernel

/-- N884 broken: `u = 7 ∉ ⟨3⟩ (mod 23)`, `u = 5 ≢ 1 (mod 3)`, wrong `s`, wrong `f`. -/
example : ¬ RRow [69] 3 23 64 25 1 1 42 7 0 := by decide +kernel

example : ¬ RRow [69] 3 23 64 25 1 1 42 5 3 := by decide +kernel

example : ¬ RRow [69] 3 23 64 25 1 1 41 4 3 := by decide +kernel

example : ¬ RRow [69] 3 23 64 25 1 1 42 4 2 := by decide +kernel

/-- N1745 (95, 54, 9), `n = 45 = 5 · 9`: `u = 6` (`≡ 5² (mod 19)`, in `⟨3⟩ (mod 95)`). -/
example : RRow [95] 5 19 54 9 1 1 30 6 2 := by decide +kernel

/-- A slab split of N884's search equals the whole search. -/
example : onGrp [3] (fun v add => wSlab (okT (rMask [69] 4 23) (23 + 1) 3 23
    ((((64 : ℕ) : ℤ) - 25).toNat / 3)) 3 v add 23 64 25 1 42 0 (2 * 23 + 1)) = true := by
  decide +kernel

end SignedDifferenceSets.Tests.SliceOrbits
