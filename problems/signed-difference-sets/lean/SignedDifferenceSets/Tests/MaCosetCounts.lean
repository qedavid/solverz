module

public import SignedDifferenceSets.MaCosetCounts

/-!
# Tests for the coset-type count kills on a Ma quotient

The type check on N3001's weights (`p = 3`, `c = 2`, defect bound 72): it holds on values
congruent mod 3, fails without the congruence and with a lowered `wA`; on N9290's (`p = 7`,
`c = 7`) it holds with the defect bound `p Q0 − Q1 = 294` and fails with 490. Controls where an
SDS exists, so `Valid` holds and only the type check and the total can tell: N131
(`SDS(32,20,4)` in `C₂ × C₁₆`, `ZMod 16`, `c = 2`: the type check passes, the total is `8 ≥ 0`),
N19 (`SDS(18,13,4)` in `C₃ × C₆`) and N3408 (`SDS(126,96,32)` in `C₁₂₆`, `ZMod 2 × ZMod 9`,
`c = 7`): the total is `< 0` but the type check fails. None is killed. Wrong certificates for
N3001 are refused: a changed `λ`, `b`, preimage or `wA`, or `−s` with the same weights; `−s` with
`w1` negated kills.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

example : classVals 3 1 2 = [-2, 1] := by decide

-- N3001's weights: every coset of 3 values in `[−2, 2]` congruent mod 3 has its row `≥ 0`.
example : typesOk ⟨0, -9, 1, -3, 9, 0⟩ 3 3 2 72 = true := by decide +kernel
-- without the congruence the coset `(1, 0, 0)` has row `−2`
example : typesOk ⟨0, -9, 1, -3, 9, 0⟩ 3 1 2 72 = false := by decide +kernel
-- with `wA = 8` the coset `(2, 2, 2)` has row `−6`
example : typesOk ⟨0, -9, 1, -3, 8, 0⟩ 3 3 2 72 = false := by decide +kernel
-- N9290's weights hold on the cosets of defect at most 294 (and 441), not on those of defect 490.
example : typesOk ⟨2058, -350, 8, -21, 147, 0⟩ 7 7 7 294 = true := by decide +kernel
example : typesOk ⟨2058, -350, 8, -21, 147, 0⟩ 7 7 7 441 = true := by decide +kernel
example : typesOk ⟨2058, -350, 8, -21, 147, 0⟩ 7 7 7 490 = false := by decide +kernel

-- N131 exists: on `ZMod 16` (`c = 2`) the weights `(8, −4, 1, 0, 0, 2)` pass the type check but
-- add up to `8 ≥ 0`.
example : (⟨2, 8, 1, 4, 2, [1], [[0, 1], [0, 1]], [[0, 1], [0, 0]], 12, ⟨8, -4, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).Valid ⟨131, [2, 16], 20, 4⟩ := by decide +kernel
example : typesOk ⟨8, -4, 1, 0, 0, 2⟩ 2 4 2 16 = true := by decide +kernel
example : (⟨2, 8, 1, 4, 2, [1], [[0, 1], [0, 1]], [[0, 1], [0, 0]], 12, ⟨8, -4, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).dmax ⟨131, [2, 16], 20, 4⟩ = 16 := by decide +kernel
example : (⟨2, 8, 1, 4, 2, [1], [[0, 1], [0, 1]], [[0, 1], [0, 0]], 12, ⟨8, -4, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).total ⟨131, [2, 16], 20, 4⟩ = 8 := by decide +kernel
example : ¬ (⟨2, 8, 1, 4, 2, [1], [[0, 1], [0, 1]], [[0, 1], [0, 0]], 12, ⟨8, -4, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).Kills ⟨131, [2, 16], 20, 4⟩ := by decide +kernel

-- N19 exists: on `ZMod 3 × ZMod 2` (`c = 3`) the weights add up to `−1 < 0`, the type check fails.
example : (⟨3, 1, 1, 2, 1, [2], [[1], [0, 1]], [[1], [0, 1]], 9, ⟨8, -4, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).Valid ⟨19, [3, 6], 13, 4⟩ := by decide +kernel
example : (⟨3, 1, 1, 2, 1, [2], [[1], [0, 1]], [[1], [0, 1]], 9, ⟨8, -4, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).total ⟨19, [3, 6], 13, 4⟩ = -1 := by decide +kernel
example : ¬ (⟨3, 1, 1, 2, 1, [2], [[1], [0, 1]], [[1], [0, 1]], 9, ⟨8, -4, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).Kills ⟨19, [3, 6], 13, 4⟩ := by decide +kernel

-- N3408 exists: on `ZMod 2 × ZMod 9` (`c = 7`, values congruent mod 8) the weights add up to
-- `−16 < 0`, the type check fails.
example : (⟨2, 1, 3, 6, 3, [9], [[1], [1]], [[9], [10]], 64, ⟨48, -12, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).Valid ⟨3408, [126], 96, 32⟩ := by decide +kernel
example : (⟨2, 1, 3, 6, 3, [9], [[1], [1]], [[9], [10]], 64, ⟨48, -12, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).total ⟨3408, [126], 96, 32⟩ = -16 := by decide +kernel
example : ¬ (⟨2, 1, 3, 6, 3, [9], [[1], [1]], [[9], [10]], 64, ⟨48, -12, 1, 0, 0, 2⟩⟩ :
    MaCosetCert).Kills ⟨3408, [126], 96, 32⟩ := by decide +kernel

-- N3001's certificate kills it (total `−18`); a changed `λ`, `b`, preimage or `wA` is refused, and
-- so is `−s` with the same weights (total `954`); `−s` with `w1` negated kills.
example : (⟨3, 1, 2, 2, 1, [2, 10], [[0, 1], [1], [0, 1]], [[0, 10], [1], [0, 21]], 54,
    ⟨0, -9, 1, -3, 9, 0⟩⟩ : MaCosetCert).total ⟨3001, [2, 60], 60, 24⟩ = -18 := by decide +kernel
example : (⟨3, 1, 2, 2, 1, [2, 10], [[0, 1], [1], [0, 1]], [[0, 10], [1], [0, 21]], 54,
    ⟨0, -9, 1, -3, 9, 0⟩⟩ : MaCosetCert).Kills ⟨3001, [2, 60], 60, 24⟩ := by decide +kernel
example : ¬ (⟨3, 1, 2, 2, 1, [2, 10], [[0, 1], [1], [0, 1]], [[0, 10], [1], [0, 21]], 54,
    ⟨0, -9, 1, -3, 9, 0⟩⟩ : MaCosetCert).Valid ⟨3001, [2, 60], 60, 25⟩ := by decide +kernel
example : ¬ (⟨3, 1, 2, 2, 2, [2, 10], [[0, 1], [1], [0, 1]], [[0, 10], [1], [0, 21]], 54,
    ⟨0, -9, 1, -3, 9, 0⟩⟩ : MaCosetCert).Valid ⟨3001, [2, 60], 60, 24⟩ := by decide +kernel
example : ¬ (⟨3, 1, 2, 2, 1, [2, 10], [[0, 1], [1], [0, 1]], [[0, 1], [1], [0, 21]], 54,
    ⟨0, -9, 1, -3, 9, 0⟩⟩ : MaCosetCert).Valid ⟨3001, [2, 60], 60, 24⟩ := by decide +kernel
example : ¬ (⟨3, 1, 2, 2, 1, [2, 10], [[0, 1], [1], [0, 1]], [[0, 10], [1], [0, 21]], 54,
    ⟨0, -9, 1, -3, 8, 0⟩⟩ : MaCosetCert).Kills ⟨3001, [2, 60], 60, 24⟩ := by decide +kernel
example : (⟨3, 1, 2, 2, 1, [2, 10], [[0, 1], [1], [0, 1]], [[0, 10], [1], [0, 21]], -54,
    ⟨0, -9, 1, -3, 9, 0⟩⟩ : MaCosetCert).total ⟨3001, [2, 60], 60, 24⟩ = 954 := by decide +kernel
example : ¬ (⟨3, 1, 2, 2, 1, [2, 10], [[0, 1], [1], [0, 1]], [[0, 10], [1], [0, 21]], -54,
    ⟨0, -9, 1, -3, 9, 0⟩⟩ : MaCosetCert).Kills ⟨3001, [2, 60], 60, 24⟩ := by decide +kernel
example : (⟨3, 1, 2, 2, 1, [2, 10], [[0, 1], [1], [0, 1]], [[0, 10], [1], [0, 21]], -54,
    ⟨0, 9, 1, -3, 9, 0⟩⟩ : MaCosetCert).Kills ⟨3001, [2, 60], 60, 24⟩ := by decide +kernel

end SignedDifferenceSets.Tests
