module

public import SignedDifferenceSets.Multipliers.Basic

/-!
# CW(91, 36) = CW(7, 4) ⊗ CW(13, 9): an SDS (91, 36, 0) in C₇ × C₁₃ without multiplier 2 or 3

A circulant weighing matrix's first row is an SDS with `λ = 0`. `cw7` (`−1` at 0, `+1` at
1, 2, 4) and `cw13` are SDSs (7, 4, 0) and (13, 9, 0); their product `sds x = cw7 x.1 · cw13 x.2`
is an SDS (91, 36, 0), and for `t = 2, 3` no `g` has `D x = D (t x − g)`, nor
`D x = −D (t x − g)`, although 2 is a multiplier of `cw7` and 3 of `cw13`.
-/

@[expose] public section

namespace SignedDifferenceSets.Multipliers.CW91

/-- CW(7, 4): `−1` at 0, `+1` at 1, 2, 4. -/
def cw7 : ZMod 7 → SignType := fun x => ofMasks 0x16 0x1 (Indexed.equiv x)

/-- CW(13, 9): `+1` at 0, 1, 3, 4, 5, 10, `−1` at 2, 7, 9. -/
def cw13 : ZMod 13 → SignType := fun x => ofMasks 0x43b 0x284 (Indexed.equiv x)

/-- The plus elements of the product, as bits over the element numbers of `Indexed`. -/
def plus : ℕ := 0x43b00010ec876284

/-- The minus elements of the product, as bits over the element numbers of `Indexed`. -/
def minus : ℕ := 0x2840000a1050843b

/-- CW(91, 36): the sign of each element. -/
def sds : ZMod 7 × ZMod 13 → SignType := fun x => ofMasks plus minus (Indexed.equiv x)

theorem sds_eq_mul : ∀ x, sds x = cw7 x.1 * cw13 x.2 := by decide +kernel

theorem isSDS_cw7 : IsSDS 4 0 cw7 := isSDS_of_checkSet (by decide +kernel)

theorem isSDS_cw13 : IsSDS 9 0 cw13 := isSDS_of_checkSet (by decide +kernel)

set_option maxRecDepth 100000 in
theorem isSDS : IsSDS 36 0 sds := isSDS_of_checkSet (by decide +kernel)

theorem hasSDS : HasSDS (ZMod 7 × ZMod 13) 36 0 := ⟨sds, isSDS⟩

/-- Control: `2` is a multiplier of `cw7`, `D x = D (2x)`. -/
theorem isMultiplier_two_cw7 : IsMultiplier cw7 2 :=
  isMultiplier_of_allTo (P := 0x16) (N := 0x1) (h := 0) (by decide) (by decide +kernel)

/-- Control: `3` is a multiplier of `cw13`, `D x = D (3x + 1)`. -/
theorem isMultiplier_three_cw13 : IsMultiplier cw13 3 :=
  isMultiplier_of_allTo (P := 0x43b) (N := 0x284) (h := 1) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem not_isMultiplier_two : ¬ IsMultiplier sds 2 :=
  not_isMultiplier_of_missOk (P := plus) (N := minus) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem not_exists_neg_two : ¬ ∃ g : ZMod 7 × ZMod 13, ∀ x, sds x = -sds (2 • x - g) :=
  not_exists_neg_of_missOk (P := plus) (N := minus) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem not_isMultiplier_three : ¬ IsMultiplier sds 3 :=
  not_isMultiplier_of_missOk (P := plus) (N := minus) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem not_exists_neg_three : ¬ ∃ g : ZMod 7 × ZMod 13, ∀ x, sds x = -sds (3 • x - g) :=
  not_exists_neg_of_missOk (P := plus) (N := minus) (by decide +kernel)

end SignedDifferenceSets.Multipliers.CW91
