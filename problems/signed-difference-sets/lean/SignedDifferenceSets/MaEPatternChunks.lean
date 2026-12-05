module

public import SignedDifferenceSets.MaEPatternFull

/-!
# C113's full check in pieces

`fullDead` is the root search and, for every `r < n'`, the supports `0 :: l` with `|l| = r`
(`fullDead_eq`). A row's check can be split into the root search and slices
`((sublistsLen r …).drop a).take m` of the supports, each checked by `decide +kernel` in its own
declaration (`suppSlice`), and reassembled by `all_drop_of` and `fullDead_of`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace MaEPattern

/-- The check of one support `0 :: l`. -/
def suppBody (p b c k n' N : ℕ) (add : ℕ → ℕ → ℕ) (roots : List (List ℤ)) (l : List ℕ) : Bool :=
  !s2Ok add (0 :: l) || (vecs p (l.length + 1)).all fun sz =>
    !decide ((sz.map fun t : ℕ => (t : ℤ) * ((p : ℤ) - t)).sum = ((p : ℤ) - 1) * n') ||
    !(roots.any fun z => boxM p b c k N z ((0 :: l).zip sz)) ||
    searchGo (fun q => List.sublistsLen (sz.getD q 0) (List.range p)) (okP p N add (0 :: l))
      (leafP p n' (0 :: l)) (l.length + 1) []

/-- The supports `0 :: l`, `|l| = r`, from number `a` on, `m` of them. -/
def suppSlice (p b c k n' N : ℕ) (add : ℕ → ℕ → ℕ) (roots : List (List ℤ)) (r a m : ℕ) : Bool :=
  (((List.sublistsLen r (List.range' 1 (N - 1))).drop a).take m).all
    (suppBody p b c k n' N add roots)

/-- The root search of `fullDead`. -/
def rootsDone (p c k : ℕ) (lam s : ℤ) (N : ℕ) (add : ℕ → ℕ → ℕ) (t : ℤ)
    (roots : List (List ℤ)) : Bool :=
  rootGo (classVals 1 0 c) t ((p : ℤ) * p)
    (fun z => !rootRel p s (k + lam * (p * c - 1)) (lam * (p * c)) N add z || decide (z ∈ roots))
    N [] (k + lam * (p * c - 1) - 2 * t * p * s + p * p * t * t * N)

theorem fullDead_eq (p b c k : ℕ) (lam s : ℤ) (n' N : ℕ) (add : ℕ → ℕ → ℕ) (t : ℤ)
    (roots : List (List ℤ)) :
    fullDead p b c k lam s n' N add t roots = (rootsDone p c k lam s N add t roots &&
      (List.range n').all fun r => (List.sublistsLen r (List.range' 1 (N - 1))).all
        (suppBody p b c k n' N add roots)) := rfl

/-- Slices of `m` from `a` on, `n` of them covering the rest, give the whole rest. -/
theorem all_drop_of {α : Type} (f : α → Bool) (L : List α) (m : ℕ) :
    ∀ (n a : ℕ), L.length ≤ a + n * m → (∀ j < n, ((L.drop (a + j * m)).take m).all f = true) →
      (L.drop a).all f = true
  | 0, a, hl, _ => by
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | n + 1, a, hl, h => by
    rw [← List.take_append_drop m (L.drop a), List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    rw [List.drop_drop]
    refine all_drop_of f L m n (a + m) (by rw [Nat.add_mul] at hl; omega) fun j hj => ?_
    have := h (j + 1) (by omega)
    rwa [show a + (j + 1) * m = a + m + j * m by ring] at this

/-- The pieces give `fullDead`. -/
theorem fullDead_of {p b c k : ℕ} {lam s : ℤ} {n' N : ℕ} {add : ℕ → ℕ → ℕ} {t : ℤ}
    {roots : List (List ℤ)} (hr : rootsDone p c k lam s N add t roots = true)
    (hs : ∀ r < n', (List.sublistsLen r (List.range' 1 (N - 1))).all
      (suppBody p b c k n' N add roots) = true) :
    fullDead p b c k lam s n' N add t roots = true := by
  rw [fullDead_eq, hr, Bool.true_and, List.all_eq_true]
  exact fun r hr' => hs r (List.mem_range.1 hr')

/-- The slices of one `r` give its supports. -/
theorem supps_of_slices {p b c k n' N : ℕ} {add : ℕ → ℕ → ℕ} {roots : List (List ℤ)} {r m : ℕ}
    (n : ℕ) (hn : (List.sublistsLen r (List.range' 1 (N - 1))).length ≤ n * m)
    (h : ∀ j < n, suppSlice p b c k n' N add roots r (j * m) m = true) :
    (List.sublistsLen r (List.range' 1 (N - 1))).all (suppBody p b c k n' N add roots) =
      true := by
  have := all_drop_of (suppBody p b c k n' N add roots) _ m n 0 (by rw [Nat.zero_add]; exact hn)
    (fun j hj => by simpa [suppSlice] using h j hj)
  simpa using this

end MaEPattern

open MaEPattern

/-- A certificate kills its row when its hypotheses hold and the search passes on `Grp ks`. -/
theorem EPatternCert.kills_of {w : Row} {c : EPatternCert} (hv : c.Valid w)
    (hpos : ∀ m ∈ c.ks, 0 < m)
    (hd : (letI := Grp.indexed c.ks hpos
      fullDead c.p c.b (c.fib w) w.k w.lam c.s c.n' (Indexed.size (Grp c.ks))
        (Indexed.addIdx (Grp c.ks)) c.t c.roots) = true) : c.Kills w :=
  ⟨hv, by unfold EPatternCert.Dead; rw [dite_eq_left hpos]; exact hd⟩

end SignedDifferenceSets
