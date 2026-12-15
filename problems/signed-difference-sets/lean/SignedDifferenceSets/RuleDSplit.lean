module

public import SignedDifferenceSets.RuleDVec

/-!
# Splitting rule D's joined-column search into small kernel checks

`jsearch` at `r + 1` remaining directions is `O.all (jstep …)` (`jsearch_succ_of`), so a row's
search splits by the first direction's option, one declaration each (`opts_eq_optsR` lets the
knapsack be computed once, as a literal); `jointCase_of` unfolds a
case of `jointCheck` to its search over a given option list, and `jointCheck_of` assembles the
row check from its arithmetic and the four cases.
-/

@[expose] public section

namespace SignedDifferenceSets.RuleD

/-- One option of `jsearch`'s top level. -/
def jstep (p m : ℕ) (t d1 : ℤ) (O : List (ℤ × List ℤ)) (r L : ℕ) (acc : List ℤ) (S : ℤ)
    (o : ℤ × List ℤ) : Bool :=
  !((addCol p L acc o.2).all fun v => decide (|v - p * d1| ≤ p + r * p)) ||
    jsearch p m t d1 O r (L + 1) (addCol p L acc o.2) (S + o.1)

theorem jsearch_succ_of {p m : ℕ} {t d1 : ℤ} {O : List (ℤ × List ℤ)} {r L : ℕ}
    {acc : List ℤ} {S : ℤ} (h : ∀ o ∈ O, jstep p m t d1 O r L acc S o = true) :
    jsearch p m t d1 O (r + 1) L acc S = true := by
  rw [jsearch]
  exact List.all_eq_true.2 h

/-- `opts` with its knapsack as an argument, so that the knapsack is computed once. -/
theorem opts_eq_optsR (p m N : ℕ) (C d0 d1 : ℤ) :
    opts p m N C d0 d1 = optsR p m C d1 (reachN (types p d0) C (N - 1)) := rfl

/-- A case of `jointCheck` from its search over the options `O`. -/
theorem jointCase_of {p m N : ℕ} {C t e0 d0 d1 : ℤ} {O : List (ℤ × List ℤ)}
    (hcond : (t - e0 * p * m) % N = 0 ∧ (t - e0 * p * m) / N % p = 0)
    (hd0 : (t - e0 * p * m) / N / p = d0) (hd1 : d0 + e0 * m = d1)
    (hO : opts p m N C d0 d1 = O)
    (h : jsearch p m t d1 O (p + 1) 0 (List.replicate (p * p) 0) 0 = true) :
    jointCase p m N C t e0 = true := by
  rw [jointCase]
  simp only [hcond, and_self, ↓reduceIte, hd0, hd1, hO, h, Bool.or_true]

/-- `jointCheck` from its arithmetic and its four cases. -/
theorem jointCheck_of {p m N k : ℕ} {lam s C : ℤ} (h0 : 0 ≤ s)
    (hs2 : s * s = k + lam * ((p * p * N : ℕ) - 1))
    (hC : p * C = p * (k + lam * (p - 1)) - (k + lam * (p * p - 1)))
    (c1 : jointCase p m N C s 1 = true) (c2 : jointCase p m N C s (-1) = true)
    (c3 : jointCase p m N C (-s) 1 = true) (c4 : jointCase p m N C (-s) (-1) = true) :
    jointCheck p m N k lam s C = true := by
  simp only [jointCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨h0, hs2⟩, hC⟩, c1⟩, c2⟩, c3⟩, c4⟩

end SignedDifferenceSets.RuleD
