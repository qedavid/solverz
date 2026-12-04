module

public import SignedDifferenceSets.MultiplierRam

/-!
# Tests for RM (`MultiplierRam.lean`)

`exists` controls for the complement exhaust: the Fano plane and Singer (13, 4, 1) (N3408, R89's
control with 24 sets, is in `MultiplierRamN3408.lean`: 1.8·10⁵ nodes). Broken inputs are
refused: `t` not `≡ q^f (mod v')`, a wrong `E`; the exhaust refuses an order that is not a
permutation of the class roots.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.MultiplierRam

open RM OrbitSearch

set_option maxRecDepth 100000

/-- `exists` controls: the Fano plane `{1, 2, 4}` in `ZMod 7` (fixed by `2`) and `{0, 1, 3, 9}`
in `ZMod 13` (fixed by `3`) pass the complement exhaust. -/
theorem fano_exhaust : CplSearch.cplExhaust [7] 3 1 2 3 [1, 3, 0] = false := by decide +kernel

theorem singer13_exhaust : CplSearch.cplExhaust [13] 4 1 3 4 [1, 2, 4, 7, 0] = false := by
  decide +kernel

/-- `t = 49` is not `≡ 3^1 (mod 44)`. -/
theorem bad_t : ¬ RMRow [132] 123 42 3 4 1 44 1 2 0 0 3 49 75 [] := by decide +kernel

/-- `E = 3`, `n' = 3` for `n = 81`: `q ∣ n'`. -/
theorem bad_E : ¬ RMRow [132] 123 42 3 3 3 44 1 2 0 0 9 47 75 [] := by decide +kernel

/-- An order missing a class root is refused. -/
theorem bad_ord : CplSearch.cplExhaust [132] 123 42 47 75 [1, 2, 3] = false := by decide +kernel

end SignedDifferenceSets.Tests.MultiplierRam
