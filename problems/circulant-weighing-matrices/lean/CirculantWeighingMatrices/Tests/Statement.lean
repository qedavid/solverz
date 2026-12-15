module

public import CirculantWeighingMatrices.Statement

/-!
# Tests for the goal

Known objects pass, broken copies and wrong weights fail, and impossible small cases are rejected.
-/

@[expose] public section

namespace CirculantWeighingMatrices

/-- The circulant Hadamard matrix of order 4: first column (1, 1, 1, −1), a CW(4, 4). -/
def hadamard4 : ZMod 4 → SignType := ![1, 1, 1, -1]

example : IsCW 4 4 hadamard4 := by unfold IsCW; decide

/-- Wrong weight: the same vector is no CW(4, 3). -/
example : ¬ IsCW 4 3 hadamard4 := by unfold IsCW; decide

/-- A broken copy: all signs `+1` gives a matrix of all ones, not `4 I`. -/
example : ¬ IsCW 4 4 ![1, 1, 1, 1] := by unfold IsCW; decide

/-- CW(7, 4): `−1` at 0 and `+1` on the squares {1, 2, 4} mod 7. -/
example : IsCW 7 4 ![-1, 1, 1, 0, 1, 0, 0] := by unfold IsCW; decide

/-- Weight 1: one nonzero entry always works (a signed permutation matrix). -/
example : IsCW 5 1 ![1, 0, 0, 0, 0] := by unfold IsCW; decide

/-- No CW(3, 4): a row of length 3 cannot have 4 nonzero entries. -/
example : ¬ HasCW 3 4 := by unfold HasCW IsCW; decide

end CirculantWeighingMatrices
