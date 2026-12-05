import SignedDifferenceSets.Multipliers.Johnsen
import SignedDifferenceSets.Tests.MaNonCyclic
open SignedDifferenceSets SignedDifferenceSets.Multipliers SignedDifferenceSets.Tests.MaNonCyclic

-- #print axioms Johnsen.N170.counterexample
-- #print axioms Johnsen.N672.counterexample
-- #print axioms Johnsen.N170.hypotheses
-- #print axioms Johnsen.N672.hypotheses
-- #print axioms sds981_ma_noncyclic_fails
-- #print axioms sds981_not_modEq_on_coset
-- #print axioms sds981_three_dvd_chi

-- the converse of exists_neg_of_isMultiplier: the two notions agree
example {G : Type*} [AddCommGroup G] [Fintype G] {D : G → SignType}
    (h : ∃ g : G, ∀ x, D x = D (-x - g)) : IsMultiplier D (Fintype.card G - 1) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun x => ?_⟩
  have hx : (Fintype.card G - 1) • x = -x := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul, Nat.sub_add_cancel Fintype.card_pos, card_nsmul_eq_zero]
  rw [hx]; exact hg x

-- the twoTorsionCard of a cyclic 2-group is 2 (sanity: s1 = 1), of C2 x C4 is 4
example : twoTorsionCard (ZMod 8) = 2 := by decide
example : twoTorsionCard (ZMod 2 × ZMod 4) = 4 := by decide
example : twoTorsionCard (ZMod 9) = 1 := by decide

-- the explicit Ma-Schmidt-shape decomposition D = <(0,1)>(2,0) + <(1,0)>(0,2) - <(1,1)>(2,2) - <(1,2)>(2,2)
def coset (u x : ZMod 3 × ZMod 3) (y : ZMod 3 × ZMod 3) : ℤ :=
  if y = x ∨ y = x + u ∨ y = x + 2 • u then 1 else 0
example : ∀ y : ZMod 3 × ZMod 3, (Tests.sds981 y : ℤ) =
    coset (0, 1) (2, 0) y + coset (1, 0) (0, 2) y - coset (1, 1) (2, 2) y - coset (1, 2) (2, 2) y := by
  decide
