module

public import SignedDifferenceSets.KroneckerExempt

/-!
# Tests for statement E (`KroneckerExempt.lean`)

On `ZMod 123 = ZMod 3 × ZMod 41` (`3⁴ ≡ −1 mod 41`): `ExemptOK` accepts `t = 4` for `n = 144`
and `t = 10` for `n = 333`, which Tan's `TanOK` refuses (the prime `3` needs no condition under
E, only `2` resp. `37` do); it refuses `t ∉ ⟨4⟩` resp. `⟨37⟩` modulo `41`, and a prime that is
not self-conjugate is not exempted (`n = 4·37`, `t = 4`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.KroneckerExempt

open _root_.SignedDifferenceSets.KroneckerExempt RuleT

example : ExemptOK 123 4 144 := by decide +kernel

example : ¬ TanOK 123 4 144 := by decide +kernel

example : ExemptOK 123 10 333 := by decide +kernel

example : ¬ TanOK 123 10 333 := by decide +kernel

/-- `7 ≡ 1 mod 3` is not in `⟨4⟩` modulo `41`: refused. -/
example : ¬ ExemptOK 123 7 144 := by decide +kernel

/-- `4` is not in `⟨37⟩` modulo `41`: refused. -/
example : ¬ ExemptOK 123 4 333 := by decide +kernel

/-- `37` is not self-conjugate modulo `123` (`37 ≡ 1 mod 3`), so `n = 148` needs `t ∈ ⟨37⟩`. -/
example : ¬ ExemptOK 123 4 148 := by decide +kernel

example : (-1 : ZMod 123).val = 122 := val_neg_one_eq (by norm_num)

end SignedDifferenceSets.Tests.KroneckerExempt
