module

public import SignedDifferenceSets.MaEPatternCheck

/-!
# Tests for C113's E-only end (`MaEPattern.lean`, `MaEPatternCheck.lean`)

The checks on small inputs: size profiles for `p = 5, 7, 3` and `n' = 4`; (S2) on `ZMod 6` holds on
the subgroup `{0, 2, 4}` and fails on `{0, 1}` and `{0, 1, 3}`. Near-misses: on `ZMod 2 × ZMod 2`
and on `ZMod 10` a support passes, so the check fails there; the kill on `ZMod 17` needs (S2)
(supports with a size profile exist) and the size profile (the singleton `{0}` passes (S2)).
Controls: rows in the regime (`j = 1`, `c < p^b`, `n' = 4`) where a `0/1` pattern exists,
`(60, 36, 0)` on `ZMod 3 × ZMod 10` (`c = 2`) and `(42, 36, 0)` on `ZMod 3 × ZMod 14` (`c = 1`), are
not killed. N16674's certificate kills its row; broken ones are refused: fibres `c ≥ p^b`
(`b = 0`), a wrong `n'`, `n' = 0`, a wrong `K`, a wrong `i`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.MaEPattern

open SignedDifferenceSets.MaEPattern

/-! ### The checks -/

-- `p = 5`: `t (5 − t) ∈ {4, 6}`, total `16`: three or four values
example : profileOk 5 2 16 = false := by decide +kernel
example : profileOk 5 3 16 = true := by decide +kernel
example : profileOk 5 4 16 = true := by decide +kernel
example : profileOk 5 5 16 = false := by decide +kernel
-- `p = 7`: `t (7 − t) ∈ {6, 10, 12}`, total `24`: two to four values
example : profileOk 7 1 24 = false := by decide +kernel
example : profileOk 7 2 24 = true := by decide +kernel
-- `p = 3`: `t (3 − t) = 2`, total `8`: exactly four values
example : profileOk 3 3 8 = false := by decide +kernel
example : profileOk 3 4 8 = true := by decide +kernel

-- (S2) on `ZMod 6`: the subgroup `{0, 2, 4}` passes, a pair does not
example : s2Ok (fun a b => (a + b) % 6) [0, 2, 4] = true := by decide +kernel
example : s2Ok (fun a b => (a + b) % 6) [0, 1] = false := by decide +kernel
example : s2Ok (fun a b => (a + b) % 6) [0, 1, 3] = false := by decide +kernel

/-! ### Near-misses -/

/-- The support check on `ZMod 1 × Grp ks`. -/
def deadOn (ks : List ℕ) (h : ∀ m ∈ ks, 0 < m) (p n' : ℕ) : Bool :=
  letI := Grp.indexed ks h
  supportsDead (Indexed.size (ZMod 1 × Grp ks)) (Indexed.addIdx (ZMod 1 × Grp ks)) p n'

-- `ZMod 17`, `p = 5`, `n' = 4`: no support survives (N16674, N16721)
example : deadOn [17] (by decide) 5 4 = true := by decide +kernel
-- `ZMod 2 × ZMod 2`: the whole group is a support with sizes `(t, t, t, t)` and (S2)
example : deadOn [2, 2] (by decide) 5 4 = false := by decide +kernel
-- `ZMod 10`, `p = 3`, `n' = 4`: a support survives (the control `(60, 36, 0)` below)
example : deadOn [10] (by decide) 3 4 = false := by decide +kernel

-- The kill needs (S2): `ZMod 17` has supports with a size profile
example : ((List.range 4).any fun r => profileOk 5 (r + 1) 16 &&
    !(List.sublistsLen r (List.range' 1 16)).isEmpty) = true := by decide +kernel
-- and the size profile: the singleton `{0}` passes (S2)
example : s2Ok (fun a b => (a + b) % 17) [0] = true := by decide +kernel

/-! ### Controls: a `0/1` pattern exists, the row is not killed -/

set_option maxRecDepth 100000 in
example : ¬ EOnlyCert.Kills ⟨0, [60], 36, 0⟩ ⟨3, 2, 1, 4, [10], [[1], [1]], [[10], [21]]⟩ := by
  decide +kernel

set_option maxRecDepth 100000 in
example : ¬ EOnlyCert.Kills ⟨0, [42], 36, 0⟩ ⟨3, 3, 1, 4, [14], [[1], [1]], [[28], [15]]⟩ := by
  decide +kernel

/-! ### Broken certificates are refused -/

/-- N16674's certificate (`MaEPatternRows.Part01`). -/
def n16674 : EOnlyCert := ⟨5, 8, 1, 4, [17], [[1], [1]], [[51], [35]]⟩

/-- N16674's row. -/
def row16674 : Row := ⟨16674, [255], 135, 35⟩

set_option maxRecDepth 100000 in
example : n16674.Kills row16674 := by decide +kernel

-- fibres `c = 3 ≥ p^b` with `b = 0`, `n' = 100`
set_option maxRecDepth 100000 in
example : ¬ EOnlyCert.Kills row16674 { n16674 with b := 0, n' := 100 } := by decide +kernel

set_option maxRecDepth 100000 in
example : ¬ EOnlyCert.Kills row16674 { n16674 with n' := 5 } := by decide +kernel

set_option maxRecDepth 100000 in
example : ¬ EOnlyCert.Kills ⟨0, [255], 135, 135⟩ { n16674 with n' := 0 } := by decide +kernel

set_option maxRecDepth 100000 in
example : ¬ EOnlyCert.Kills row16674 { n16674 with ks := [51] } := by decide +kernel

set_option maxRecDepth 100000 in
example : ¬ EOnlyCert.Kills row16674 { n16674 with i := 4 } := by decide +kernel

end SignedDifferenceSets.Tests.MaEPattern
