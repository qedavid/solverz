module

public import SignedDifferenceSets.SetCheck

/-!
# Numerical multipliers, and a kernel check that `t` is none

`t` is a multiplier of `D : G → SignType` when the multiplied set `D^(t)` (`t x` carries the sign
of `x`) is a translate `D + g`: `D x = D (t x − g)` for all `x`, the form of
`IsSDS.exists_multiplier` (C9); numerical when `t` is prime to `|G|`. For `D` given by masks over
`Indexed G`, `missOk` tests, for one element number `h`, that some `x` has
`D x ≠ e · D (t x + h)`; true at every `h` rules out `D x = e · D (t x − g)` for every `g`
(`not_exists_of_missOk`), with `e = 1` (`IsMultiplier`) or `e = −1`.
-/

@[expose] public section

namespace SignedDifferenceSets

/-- `t` is a multiplier of `D`: `D^(t) = D + g` for some `g`, i.e. `D x = D (t x − g)`. -/
def IsMultiplier {G : Type*} [AddCommGroup G] (D : G → SignType) (t : ℕ) : Prop :=
  ∃ g : G, ∀ x, D x = D (t • x - g)

namespace Multipliers

/-- The number of `t • x`, from the number `i` of `x`. -/
def nsmulIdx (G : Type*) [AddCommGroup G] [Indexed G] : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, i => Indexed.addIdx G (nsmulIdx G t i) i

/-- Whether some `x < |G|` has `D x ≠ e · D (t x + h)`, `D` given by the masks `P`, `N`. -/
def missOk (G : Type*) [AddCommGroup G] [Indexed G] (P N t : ℕ) (e : SignType) (h : ℕ) : Bool :=
  !allTo (fun i => ofMasks P N i == e * ofMasks P N (Indexed.addIdx G (nsmulIdx G t i) h))
    (Indexed.size G)

variable {G : Type*} [AddCommGroup G] [Indexed G]

theorem equiv_nsmul (t : ℕ) (x : G) :
    (Indexed.equiv (t • x) : ℕ) = nsmulIdx G t (Indexed.equiv x) := by
  induction t with
  | zero => rw [zero_nsmul, Indexed.equiv_zero, nsmulIdx]
  | succ t ih => rw [succ_nsmul, Indexed.equiv_add, ih, nsmulIdx]

/-- `D x = e · D (t x + h)` at every number `x`, read off at `g = −h`. -/
theorem allTo_of_exists {P N t : ℕ} {e : SignType} (g : G)
    (hg : ∀ x, ofMasks P N (Indexed.equiv x) = e * ofMasks P N (Indexed.equiv (t • x - g))) :
    allTo (fun i => ofMasks P N i ==
      e * ofMasks P N (Indexed.addIdx G (nsmulIdx G t i) (Indexed.equiv (-g)))) (Indexed.size G) =
        true := by
  refine (allTo_iff _ _).2 fun i hi => ?_
  have hx := hg (Indexed.equiv.symm ⟨i, hi⟩)
  rw [sub_eq_add_neg, Indexed.equiv_add, equiv_nsmul, Equiv.apply_symm_apply] at hx
  exact beq_iff_eq.2 hx

/-- `missOk` at every `h`: no `g` has `D x = e · D (t x − g)` for all `x`. -/
theorem not_exists_of_missOk {P N t : ℕ} {e : SignType}
    (hc : allTo (missOk G P N t e) (Indexed.size G) = true) :
    ¬ ∃ g : G, ∀ x, ofMasks P N (Indexed.equiv x) =
      e * ofMasks P N (Indexed.equiv (t • x - g)) := by
  rintro ⟨g, hg⟩
  have hh := (allTo_iff _ _).1 hc (Indexed.equiv (-g)) (Indexed.equiv (-g)).isLt
  rw [missOk, allTo_of_exists g hg] at hh
  exact absurd hh (by decide)

/-- `missOk` with `e = 1` at every `h`: `t` is no multiplier. -/
theorem not_isMultiplier_of_missOk {P N t : ℕ}
    (hc : allTo (missOk G P N t 1) (Indexed.size G) = true) :
    ¬ IsMultiplier (fun x : G => ofMasks P N (Indexed.equiv x)) t :=
  fun ⟨g, hg⟩ => not_exists_of_missOk hc ⟨g, fun x => by rw [one_mul]; exact hg x⟩

/-- `missOk` with `e = −1` at every `h`: no `g` has `D^(t) = −(D + g)`. -/
theorem not_exists_neg_of_missOk {P N t : ℕ}
    (hc : allTo (missOk G P N t (-1)) (Indexed.size G) = true) :
    ¬ ∃ g : G, ∀ x, ofMasks P N (Indexed.equiv x) = -ofMasks P N (Indexed.equiv (t • x - g)) :=
  fun ⟨g, hg⟩ => not_exists_of_missOk hc ⟨g, fun x => by rw [neg_one_mul]; exact hg x⟩

/-- A positive check: `D x = D (t x + h)` at every number `x` makes `t` a multiplier
(`g = −h`). -/
theorem isMultiplier_of_allTo {P N t h : ℕ} (hh : h < Indexed.size G)
    (hc : allTo (fun i => ofMasks P N i == ofMasks P N (Indexed.addIdx G (nsmulIdx G t i) h))
      (Indexed.size G) = true) :
    IsMultiplier (fun x : G => ofMasks P N (Indexed.equiv x)) t := by
  refine ⟨-Indexed.equiv.symm ⟨h, hh⟩, fun x => ?_⟩
  have := (allTo_iff _ _).1 hc (Indexed.equiv x) (Indexed.equiv x).isLt
  dsimp only
  rw [sub_neg_eq_add, Indexed.equiv_add, equiv_nsmul, Equiv.apply_symm_apply]
  exact beq_iff_eq.1 this

end Multipliers

end SignedDifferenceSets
