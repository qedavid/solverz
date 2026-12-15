module

public import SignedDifferenceSets.Multipliers.Basic
public import SignedDifferenceSets.SetRows.Big.Part58

/-!
# O448: neither 2 nor 7 is a multiplier of the (285, 213, 17) SDS N21455

`n = 196 = 2² · 7²` is prime to `v = 285`; for `t = 2` and `t = 7` no `g` has
`D x = D (t x − g)`, nor `D x = −D (t x − g)`.
-/

@[expose] public section

namespace SignedDifferenceSets.Multipliers.N21455

open SetRows.N21455

set_option maxRecDepth 100000 in
theorem not_isMultiplier_two : ¬ IsMultiplier sds 2 :=
  not_isMultiplier_of_missOk (P := plus) (N := minus) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem not_exists_neg_two : ¬ ∃ g : ZMod 285, ∀ x, sds x = -sds (2 • x - g) :=
  not_exists_neg_of_missOk (P := plus) (N := minus) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem not_isMultiplier_seven : ¬ IsMultiplier sds 7 :=
  not_isMultiplier_of_missOk (P := plus) (N := minus) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem not_exists_neg_seven : ¬ ∃ g : ZMod 285, ∀ x, sds x = -sds (7 • x - g) :=
  not_exists_neg_of_missOk (P := plus) (N := minus) (by decide +kernel)

end SignedDifferenceSets.Multipliers.N21455
