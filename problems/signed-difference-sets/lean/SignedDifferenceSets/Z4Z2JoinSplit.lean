module

public import SignedDifferenceSets.Z4Z2Join

/-!
# `Z4Z2Join.joinZO` split over the second real channel

`joinZO c v M E₀ O A …` runs `a₁` over `O` and `a₂` over `A` (`a₃`, `d₁`, `d₂` come from the
buckets). A heavy first choice is checked in chunks `(A.drop n).take w` of `a₂`, one
declaration each, and joined here (`joinZO_a_step`, `joinZO_of_drop_zero`).
-/

@[expose] public section

namespace SignedDifferenceSets

namespace Z4Z2Join

theorem all_all_drop_step {α β : Type*} {O : List α} {L : List β} {f : α → β → Bool} {n w : ℕ}
    (h1 : (O.all fun a => ((L.drop n).take w).all (f a)) = true)
    (h2 : (O.all fun a => (L.drop (n + w)).all (f a)) = true) :
    (O.all fun a => (L.drop n).all (f a)) = true := by
  have e : (L.drop n).drop w = L.drop (n + w) := by simp [List.drop_drop]
  simp only [List.all_eq_true] at h1 h2 ⊢
  intro a ha b hb
  rw [← List.take_append_drop w (L.drop n), e, List.mem_append] at hb
  rcases hb with hb | hb
  exacts [h1 a ha b hb, h2 a ha b hb]

/-- The check for `a₂` in `A.drop n` from a chunk `(A.drop n).take w` and the rest. -/
theorem joinZO_a_step {c : ℤ} {v M : ℕ} {E₀ : List ℤ} {O A : List (List ℤ)}
    {BkR BkC BkD : List (ℕ × List (List ℤ))} {n w : ℕ}
    (h1 : joinZO c v M E₀ O ((A.drop n).take w) BkR BkC BkD = true)
    (h2 : joinZO c v M E₀ O (A.drop (n + w)) BkR BkC BkD = true) :
    joinZO c v M E₀ O (A.drop n) BkR BkC BkD = true :=
  all_all_drop_step (L := A) h1 h2

theorem joinZO_of_drop_zero {c : ℤ} {v M : ℕ} {E₀ : List ℤ} {O A : List (List ℤ)}
    {BkR BkC BkD : List (ℕ × List (List ℤ))}
    (h : joinZO c v M E₀ O (A.drop 0) BkR BkC BkD = true) :
    joinZO c v M E₀ O A BkR BkC BkD = true := h

/-- Nothing left: `a₂` runs over the empty list. -/
theorem joinZO_drop_length {c : ℤ} {v M : ℕ} {E₀ : List ℤ} {O A : List (List ℤ)}
    {BkR BkC BkD : List (ℕ × List (List ℤ))} :
    joinZO c v M E₀ O (A.drop A.length) BkR BkC BkD = true := by
  simp [joinZO]

end Z4Z2Join

end SignedDifferenceSets
