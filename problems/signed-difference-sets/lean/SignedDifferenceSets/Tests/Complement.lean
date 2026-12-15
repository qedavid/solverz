module

public import SignedDifferenceSets.Complement

/-!
# Tests for complement positivity

Control: N131 exists (`SDS(32,20,4)` in `C₂ × C₁₆`, its set from `objects/`): the set is an SDS,
its complement correlation is `μ = 32 − 2·12 + 4 = 12` at every `g ≠ 0` (`IsSDS.pairCount_compl`),
`4 cN ≤ μ` everywhere and `cN` is even at the involutions, and `CompRow.Kills` fails for every
subgroup of involutions and `a ≤ 2` the rule could use. N3809's certificate kills; broken ones
are refused: a wrong `s`, a weaker `a`, dependent generators, a generator of order 4.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

/-- N131's set (`objects/`): `SDS(32, 20, 4)` in `ZMod 2 × ZMod 16`. -/
def d131 (x : ZMod 2 × ZMod 16) : SignType :=
  if x ∈ ([(0, 0), (0, 4), (0, 6), (0, 7), (0, 8), (0, 14), (1, 0), (1, 1), (1, 2), (1, 4),
      (1, 5), (1, 8), (1, 9), (1, 10), (1, 13), (1, 15)] : List (ZMod 2 × ZMod 16)) then 1
  else if x ∈ ([(0, 12), (0, 15), (1, 7), (1, 12)] : List (ZMod 2 × ZMod 16)) then -1 else 0

example : IsSDS 20 4 d131 := by unfold IsSDS; decide +kernel

example : ∑ x, (d131 x : ℤ) = 12 := by decide +kernel

-- the identity: `μ = 12` at every `g ≠ 0`
example : ∀ g : ZMod 2 × ZMod 16, g ≠ 0 → pairCount (compl d131) (compl d131) g = 12 := by
  decide +kernel

-- `4 cN ≤ μ`, and `cN ∈ {0, 2}` at the three involutions
example : ∀ g : ZMod 2 × ZMod 16, g ≠ 0 → 4 * pairCount (nInd d131) (nInd d131) g ≤ 12 := by
  decide +kernel

example : ∀ g : ZMod 2 × ZMod 16, g ≠ 0 → g + g = 0 →
    pairCount (nInd d131) (nInd d131) g = 0 ∨ pairCount (nInd d131) (nInd d131) g = 2 := by
  decide +kernel

-- the rule does not fire on N131
example : ¬ (⟨[2, 16], 20, 4, 12, 0, []⟩ : CompRow).Kills := by decide +kernel
example : ¬ (⟨[2, 16], 20, 4, 12, 1, [[1, 0]]⟩ : CompRow).Kills := by decide +kernel
example : ¬ (⟨[2, 16], 20, 4, 12, 1, [[1, 0], [0, 8]]⟩ : CompRow).Kills := by decide +kernel
example : ¬ (⟨[2, 16], 20, 4, 12, 2, [[1, 0], [0, 8]]⟩ : CompRow).Kills := by decide +kernel

-- N3809 (`SDS(128,124,60)` in `C₂⁷`): `E` of 32 involutions, `a = 4`
example : (⟨[2, 2, 2, 2, 2, 2, 2], 124, 60, 88, 4, [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0]]⟩ : CompRow).Kills := by
  decide +kernel

-- refused: `s = 87`
example : ¬ (⟨[2, 2, 2, 2, 2, 2, 2], 124, 60, 87, 4, [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0]]⟩ : CompRow).Kills := by
  decide +kernel

-- refused: `a = 2` leaves `2aem − va(a+1) = 1536 ≤ 1984`
example : ¬ (⟨[2, 2, 2, 2, 2, 2, 2], 124, 60, 88, 2, [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0]]⟩ : CompRow).Kills := by
  decide +kernel

-- refused: the fifth generator is the sum of the first two
example : ¬ (⟨[2, 2, 2, 2, 2, 2, 2], 124, 60, 88, 4, [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0]]⟩ : CompRow).Kills := by
  decide +kernel

-- refused: N3810 (`[2,2,2,2,2,4]`) with a generator of order 4
example : ¬ (⟨[2, 2, 2, 2, 2, 4], 124, 60, 88, 4, [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1]]⟩ : CompRow).Kills := by
  decide +kernel

end SignedDifferenceSets.Tests
