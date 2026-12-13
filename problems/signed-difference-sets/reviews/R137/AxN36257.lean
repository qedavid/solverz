import SignedDifferenceSets.Statement
import SignedDifferenceSets.TomographyQuotRows.N36257

/-! R137: N36257's theorem against the plain statement, its axioms, and negative controls. -/

open SignedDifferenceSets

/-- The row as the table states it, default instances. -/
example : ¬ HasSDS (ZMod 11 × ZMod 33) 333 (54 : ℤ) :=
  TomographyQuotRows.N36257.not_hasSDS

/-- The same with `HasSDS`/`IsSDS` unfolded by hand. -/
example : ¬ ∃ D : ZMod 11 × ZMod 33 → SignType,
    (Finset.univ.filter fun x => D x ≠ 0).card = 333 ∧
    ∀ g : ZMod 11 × ZMod 33, g ≠ 0 → ∑ x, ((D x : ℤ) * (D (x + g) : ℤ)) = 54 :=
  TomographyQuotRows.N36257.not_hasSDS

#check @TomographyQuotRows.N36257.not_hasSDS
#print axioms TomographyQuotRows.N36257.not_hasSDS

-- negative controls: each `have` must fail to elaborate
example : True := by
  fail_if_success
    have : ¬ HasSDS (ZMod 11 × ZMod 33) 333 (55 : ℤ) := TomographyQuotRows.N36257.not_hasSDS
  fail_if_success
    have : ¬ HasSDS (ZMod 11 × ZMod 33) 334 (54 : ℤ) := TomographyQuotRows.N36257.not_hasSDS
  fail_if_success
    have : ¬ HasSDS (ZMod 363) 333 (54 : ℤ) := TomographyQuotRows.N36257.not_hasSDS
  fail_if_success
    have : ¬ HasSDS (ZMod 11 × ZMod 33) 333 (134 : ℤ) := TomographyQuotRows.N36257.not_hasSDS
  trivial
