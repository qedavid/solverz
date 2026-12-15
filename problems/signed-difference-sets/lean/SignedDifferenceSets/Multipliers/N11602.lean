module

public import SignedDifferenceSets.Multipliers.Basic
public import SignedDifferenceSets.Answer.N11602

/-!
# O63: 2 is no multiplier of the (217, 112, 12) SDS N11602

`n = 100` is prime to `v = 217`, and `5 ∣ n` is a multiplier, but `2 ∣ n` is not: no `g` has
`D x = D (2x − g)`, nor `D x = −D (2x − g)`.
-/

@[expose] public section

namespace SignedDifferenceSets.Multipliers.N11602

open Answer.N11602

set_option maxRecDepth 100000 in
theorem not_isMultiplier_two : ¬ IsMultiplier sds 2 :=
  not_isMultiplier_of_missOk (P := plus) (N := minus) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem not_exists_neg_two : ¬ ∃ g : ZMod 217, ∀ x, sds x = -sds (2 • x - g) :=
  not_exists_neg_of_missOk (P := plus) (N := minus) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Control: `5` is a multiplier, `D x = D (5x)`. -/
theorem isMultiplier_five : IsMultiplier sds 5 :=
  isMultiplier_of_allTo (P := plus) (N := minus) (h := 0) (by decide) (by decide +kernel)

end SignedDifferenceSets.Multipliers.N11602
