module

public import SignedDifferenceSets.TwoPowerSlices

/-!
# SC2's row check split by subtree

`lvl E s (a + n)` is the union over the level-`a` vectors `q` of their subtrees `lvlFrom E a q n`
(`lvl_add`). So `rowCheck` holds once `lagOK` holds, the level-`a` vectors are listed, and every
subtree passes `subCheck` (`rowCheck_of_split`): one kernel check per subtree.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace TwoPowerSlices

/-- The subtree below the level-`a` vector `q`, `n` levels deep. -/
def lvlFrom (E : ℤ) (a : ℕ) (q : List ℤ) : ℕ → List (List ℤ)
  | 0 => [q]
  | n + 1 => (lvlFrom E a q n).flatMap fun p =>
      (List.range (2 ^ (a + n))).flatMap fun j0 =>
        [child E (2 ^ (a + n)) p j0 1, child E (2 ^ (a + n)) p j0 (-1)]

theorem lvl_add (E s : ℤ) (a : ℕ) :
    ∀ n, lvl E s (a + n) = (lvl E s a).flatMap fun q => lvlFrom E a q n
  | 0 => by simp [lvlFrom]
  | n + 1 => by
    rw [← Nat.add_assoc, lvl, lvl_add E s a n, List.flatMap_assoc]
    rfl

/-- A leaf fails: a negative mass, or the Lagrangian bound exceeds `NN`. -/
def leafOK (R c : ℕ) (NN : ℕ) (p : ℤ) (G : List ℤ) (g : List ℤ) : Bool :=
  !((g.map fun x => (2 * R * c : ℤ) - x).all (0 ≤ ·)) ||
    decide ((NN : ℤ) < ((g.map fun x => G.getD ((2 * R * c : ℤ) - x).toNat 0).sum + p * R))

/-- Every leaf of the subtree below `q` fails. -/
def subCheck (R c : ℕ) (E : ℤ) (a : ℕ) (q : List ℤ) (n NN : ℕ) (p : ℤ) (G : List ℤ) : Bool :=
  (lvlFrom E a q n).all (leafOK R c NN p G)

theorem rowCheck_of_split {T : List (List ℕ)} {R c : ℕ} {E s : ℤ} {a n B NN : ℕ} {p : ℤ}
    {G : List ℤ} {Ps : List (List ℤ)} (hB : a + n = B) (hlag : lagOK T R p G = true)
    (hP : lvl E s a = Ps) (h : Ps.all (fun q => subCheck R c E a q n NN p G) = true) :
    rowCheck T R c E s B NN p G = true := by
  subst hB
  rw [rowCheck, hlag, Bool.true_and, lvl_add, hP]
  simp only [List.all_eq_true, List.mem_flatMap, subCheck] at h ⊢
  rintro g ⟨q, hq, hg⟩
  exact h q hq g hg

end TwoPowerSlices

end SignedDifferenceSets
