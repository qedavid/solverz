module

public import SignedDifferenceSets.Fold

/-!
# Tests for `Fold.lean`

A `(16, 6, 2)` difference set on `ZMod 2 × ZMod 8`, `{(0,0), (0,1), (0,2), (0,4), (1,1), (1,6)}`,
folds to `X = [0] + [2] + [4] − [6]` on `ZMod 8`, a CW(8, 4); the kernel checks both directly.
A set that is not a difference set is refused.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.Fold

/-- The support of the `(16, 6, 2)` difference set. -/
def support : Finset (ZMod 2 × ZMod 8) := {(0, 0), (0, 1), (0, 2), (0, 4), (1, 1), (1, 6)}

/-- Its indicator. -/
def ds (x : ZMod 2 × ZMod 8) : SignType := if x ∈ support then 1 else 0

theorem isDS : IsDS 6 2 ds := by unfold IsDS IsSDS; decide +kernel

/-- The fold, computed: `+1` at `0, 2, 4`, `−1` at `6`. -/
theorem fold_eq :
    fold ds = fun h => if h = 0 ∨ h = 2 ∨ h = 4 then 1 else if h = 6 then -1 else 0 := by
  funext h
  revert h
  decide +kernel

-- The theorem's conclusion, and the same checked directly by the kernel.
example : IsSDS 4 0 (fold ds) := isDS.isSDS_fold
example : IsSDS 4 0 (fold ds) := by unfold IsSDS; decide +kernel
example : HasSDS (ZMod 8) 4 0 := HasDS.hasSDS_fold_nat (l := 2) ⟨ds, isDS⟩

-- A broken set (`(1, 6)` replaced by `(1, 7)`) is not a difference set.
example : ¬ IsDS 6 2 (fun x : ZMod 2 × ZMod 8 =>
    if x ∈ ({(0, 0), (0, 1), (0, 2), (0, 4), (1, 1), (1, 7)} : Finset _) then 1 else 0) := by
  unfold IsDS IsSDS; decide +kernel

end SignedDifferenceSets.Tests.Fold
