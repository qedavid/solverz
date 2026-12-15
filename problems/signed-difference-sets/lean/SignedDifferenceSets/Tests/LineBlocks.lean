module

public import SignedDifferenceSets.LineBlocks

/-!
# Tests for S8's line blocks (`LineBlocks.lean`)

Control: the (50, 29, 4) SDS on `ZMod 5 × ZMod 10` (`objects/O115.txt`, row N369; `q = 5`,
`V = ZMod 2`). Its six classes pass `ClsData.Ok`, their bracket is `25 [y = 0]` on `ker ρ`, so
every hypothesis of `not_hasSDS_data` but the row check holds; the row check refuses to fire
(`excluded 5 2 29 = false`, nor for O100's (18, 13, 4) on `ZMod 3 × ZMod 6`). Its fibres
have the types the theorem predicts: sums `5 · (1, 2)`, owned classes `(a, b) = (1, 2)` and
`(3, 0)`, supports `13 + 16 = 29` (computed from the set). Refusals: the dual hyperoval type
`(Δ, a, b) = (1, 5, 1)` (`k_c = q²`, a line with even sum), a class list with a line twice (the
bracket fails), a wrong self-conjugacy exponent, the set with one sign flipped.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.LineBlocks

open SignedDifferenceSets.FibreBlock SignedDifferenceSets.LineBlocks Finset

/-- The plus points of `objects/O115.txt`. -/
def plus50 : List (ℕ × ℕ) :=
  [(0, 6), (0, 8), (1, 1), (1, 2), (1, 3), (1, 6), (1, 9), (2, 1), (2, 3), (2, 4), (2, 5), (2, 7),
    (2, 8), (3, 2), (3, 4), (3, 5), (3, 7), (3, 9), (4, 0), (4, 1), (4, 5), (4, 9)]

/-- Its minus points. -/
def minus50 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 5), (1, 0), (2, 0), (2, 9), (3, 0)]

/-- The set as a sign function. -/
def D50 (x : Grp [5, 10]) : SignType :=
  if (x.1.val, x.2.val) ∈ plus50 then 1 else if (x.1.val, x.2.val) ∈ minus50 then -1 else 0

theorem isSDS_D50 : IsSDS 29 4 D50 := by
  unfold IsSDS; decide +kernel

/-- The six lines through `0` of `(ZMod 5)²` (`x₁`, `x₂ mod 5`) over `ρ = x₂ mod 2`. -/
def data50 : Fin 6 → ClsData := ![
  ⟨1, [[0, 1], [0, 1]], [[0, 6], [0, 5]]⟩,
  ⟨1, [[1, 0], [0, 1]], [[1, 0], [0, 1]]⟩,
  ⟨1, [[1, 1], [0, 1]], [[0, 6], [0, 5]]⟩,
  ⟨1, [[1, 2], [0, 1]], [[0, 8], [0, 5]]⟩,
  ⟨1, [[1, 3], [0, 1]], [[0, 2], [0, 5]]⟩,
  ⟨1, [[1, 4], [0, 1]], [[0, 4], [0, 5]]⟩]

theorem ok50 : ∀ j, (data50 j).Ok [5, 10] 2 [] [[0, 1]] 5 := by decide +kernel

/-- `ρ`. -/
def ρ50 : Grp [5, 10] →+ Grp [2] := linMap [5, 10] [2] [[0, 1]] (by decide)

theorem bracket50 : ∀ y, ρ50 y = 0 →
    bracket (fun j => (data50 j).toCls (ok50 j)) y = ((5 : ℤ) * 5) * if y = 0 then 1 else 0 := by
  decide +kernel

theorem selfConj50 : ∀ x : Grp [2], 5 ^ 1 • x = -x := by decide

/-- The row check does not fire on N369 (it has a set) nor on O100's parameters. -/
theorem not_excluded : excluded 5 2 29 = false ∧ excluded 3 2 13 = false := by decide +kernel

/-- The control's fibre sums are `5 · (1, 2)`. -/
theorem fibre_sums50 : contract ρ50 D50 0 = 5 * 1 ∧ contract ρ50 D50 1 = 5 * 2 := by
  decide +kernel

/-- The control's fibre types `(Δ, a, b) = (1, 1, 2), (2, 3, 0)` pass, fill `6 = q + 1` classes
and give `k = 13 + 16 = 29`. -/
theorem types50 : TypeOk 5 1 1 2 ∧ TypeOk 5 2 3 0 ∧ (1 + 2) + (3 + 0) = 5 + 1 ∧
    kOf 5 1 (1 + 2) + kOf 5 2 (3 + 0) = 29 := by decide

/-- A row the check excludes (N373). -/
theorem excluded_N373 : excluded 5 2 37 = true := by decide +kernel

/-- Refused: the dual hyperoval type (`τ = 1`, five lines of one sign and one of the other). -/
theorem hyperoval_refused : ¬ TypeOk 5 1 5 1 := by decide

/-- Refused: a class list with the first line twice fails the bracket identity. -/
theorem bracket_refused : ¬ ∀ y, ρ50 y = 0 →
    bracket (fun j => (data50 (if j = 1 then 0 else j)).toCls (ok50 _)) y =
      ((5 : ℤ) * 5) * if y = 0 then 1 else 0 := by
  decide +kernel

/-- Refused: `5² ≢ −1` on `ZMod 3`. -/
theorem selfConj_refused : ¬ ∀ x : Grp [3], 5 ^ 2 • x = -x := by decide

/-- Refused: the set with the sign at `0` flipped. -/
theorem isSDS_refused : ¬ IsSDS 29 4 (Function.update D50 0 1) := by
  unfold IsSDS; decide +kernel

end SignedDifferenceSets.Tests.LineBlocks
