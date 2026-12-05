module

public import SignedDifferenceSets.OrbitLattice

/-!
# `ModQSplit.RowOK` from its parts

The kernel keeps a declaration's reductions in memory, and `RowOK`'s period passes (`pairOK`:
`v · (f + r)` list steps per pair) dominate a row's peak. `rowOK_of_parts` assembles `RowOK` from
the row's arithmetic and labels (`RowOK` with no pairs) and the pairs' checks, each of which can
be its own declaration.
-/

@[expose] public section

namespace SignedDifferenceSets.OrbitLattice

/-- `RowOK` from `RowOK` without pairs, the pairs' periods and the pairs' rows. -/
theorem rowOK_of_parts {v k : ℕ} {lam : ℤ} {t q : ℕ} {labs exps reps : List ℕ}
    {fls rhos : List (List ℕ)} {prs : List (List ℕ × List ℕ)}
    (h0 : ModQSplit.RowOK v k lam t q labs exps reps [] [] [])
    (hfr : fls.length = rhos.length)
    (hp : (fls.zip rhos).all (fun fr => ModQSplit.pairOK q reps.length labs fr.1 fr.2) = true)
    (hprs : ModQSplit.pairsOf v labs reps rhos = prs) :
    ModQSplit.RowOK v k lam t q labs exps reps fls rhos prs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, -⟩ := h0
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfr, hp, hprs⟩

end SignedDifferenceSets.OrbitLattice
