module

public import SignedDifferenceSets.FibreResidueSearch

/-!
# Tests for the fibre residues (G2 angle 3, R91)

`exists` controls must pass: O215 (160, 40, 4) on `Z₂ × Z₁₆ × Z₅` (`t = 81` fixes `U`, `f = 1`,
`N = 32`, `s = 26`) is not ruled out by `varCheck`; O95 (20, 11, 2) on `Z₄ × Z₅`, fixed by `3`
(C65), has fibre sums `[1, 1, 4, 1]` on `Z₄`, which `resSearch` must find (`s = 7`, `f = 2`).
Broken inputs are refused: the N69943 check with `f = 1` (no residue filter), a wrong cycle length,
a wrong tie in the search order, and the O95 order for `Z₄` used with `t = 1` on a tie.
-/

namespace SignedDifferenceSets.FibreResidue

open FixedFibre

-- `exists` controls
example : varCheck 32 5 1 (40 + 4 * ((5 : ℤ) - 1)) 26 = false := by decide +kernel
example : OrderOK (Indexed.size (ZMod 4)) (Indexed.addIdx (ZMod 4)) 3 [1, 3, 0, 2] [2, 0, 3, 1]
    [false, true, false, false] = true := by decide +kernel
example : resSearch (Indexed.size (ZMod 4)) (Indexed.addIdx (ZMod 4)) (5 : ℕ)
    ((11 : ℕ) + 2 * (((5 : ℕ) : ℤ) - 1)) (2 * (5 : ℕ)) (11 : ℕ) 7 2 [2, 0, 3, 1]
    [false, true, false, false] = false := by decide +kernel

-- broken inputs: no residue filter, wrong cycle length, wrong ties
example : varCheck 16 31 1 (454 + 258 * ((31 : ℤ) - 1)) 358 = false := by decide +kernel
example : ¬ OrbitCert 31 ((49 : ℕ) : ZMod 31) {1, 30} 5 := by decide
example : OrderOK (Indexed.size (ZMod 4)) (Indexed.addIdx (ZMod 4)) 1 [1, 3, 0, 2] [2, 0, 3, 1]
    [false, true, false, false] = false := by decide +kernel
example : OrderOK (Indexed.size (ZMod 4 × ZMod 4)) (Indexed.addIdx (ZMod 4 × ZMod 4)) 3
    [1, 3, 4, 12, 5, 15, 6, 14, 7, 13, 9, 11, 0, 2, 8, 10]
    [12, 0, 13, 1, 2, 4, 6, 8, 14, 10, 15, 11, 3, 9, 7, 5]
    [false, true, false, true, false, true, false, true, false, true, false, true,
      false, true, false, false] = false := by decide +kernel

end SignedDifferenceSets.FibreResidue
