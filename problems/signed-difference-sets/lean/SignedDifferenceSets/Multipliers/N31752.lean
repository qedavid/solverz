module

public import SignedDifferenceSets.Multipliers.Basic
public import SignedDifferenceSets.SetRows.Big.Part76

/-!
# O500: 2 is no multiplier of the (343, 99, 1) SDS N31752 in C₇ × C₄₉

`2 ∣ n = 98`, `2 ∤ v = 343` and `2 > λ = 1`, yet no `g` has `D x = D (2x − g)`, nor
`D x = −D (2x − g)`.
-/

@[expose] public section

namespace SignedDifferenceSets.Multipliers.N31752

open SetRows.N31752

set_option maxRecDepth 100000 in
theorem not_isMultiplier_two : ¬ IsMultiplier sds 2 :=
  not_isMultiplier_of_missOk (P := plus) (N := minus) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem not_exists_neg_two : ¬ ∃ g : ZMod 7 × ZMod 49, ∀ x, sds x = -sds (2 • x - g) :=
  not_exists_neg_of_missOk (P := plus) (N := minus) (by decide +kernel)

end SignedDifferenceSets.Multipliers.N31752
