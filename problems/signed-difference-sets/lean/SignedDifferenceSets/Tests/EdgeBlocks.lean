module

public import SignedDifferenceSets.EdgeBlocks
public import SignedDifferenceSets.Tests.EdgeSplit

/-!
# Tests for E4c (G6 angle A, R76)

`exists` control: N3545 (128, 68, 4) on `Z₂² × Z₃₂` (O161) has `k − λ = 4³` and
`U = Z₃₂ × Z₂²`; every part of its `BlockCert` fits except the Cauchy–Schwarz kill
(`12 · 96 ≥ 576`), so E4c does not fire. Broken inputs are refused on N1835: a wrong element of
`S`, and `S` of the wrong size.
-/

@[expose] public section

namespace SignedDifferenceSets.EdgeBlocksTests

open EdgeSplitTests

/-- N3545's kernel `S = W ∪ (W + h)`. -/
def s3545 : List (List ℕ) :=
  [[0, 0, 0], [0, 0, 16], [0, 1, 0], [0, 1, 16], [1, 0, 0], [1, 0, 16], [1, 1, 0], [1, 1, 16]]

/-- N3545's E4c certificate. -/
def n3545Block : BlockCert := ⟨n3545Cert, [16], [[0, 0, 1]], [[0, 0, 1]], s3545⟩

-- `exists` control: all checks but the kill hold, and the kill fails
example : n3545Cert.Ok ⟨3545, [2, 2, 32], 68, 4⟩ := by decide +kernel
example : ((68 : ℕ) : ℤ) - 4 = 2 ^ (2 * 3) := by decide
example : MapOk [2, 2, 32] [16] [[0, 0, 1]] ∧ SurjCert [2, 2, 32] [16] [[0, 0, 1]] [[0, 0, 1]] ∧
    (∀ x ∈ s3545, ModEqs [16] (evalMap [2, 2, 32] x [16] [[0, 0, 1]]) []) ∧
    (s3545.map (Grp.ofList [2, 2, 32])).Nodup ∧
    (∀ M ∈ n3545Cert.maps, List.Perm (s3545.map (Grp.ofList [2, 2, 32]))
      (M.L.map (Grp.ofList [2, 2, 32]) ++
        M.L.map fun x => Grp.ofList [2, 2, 32] x + Grp.ofList [2, 2, 32] [0, 0, 16])) := by
  decide +kernel
example : ¬ n3545Block.Ok ⟨3545, [2, 2, 32], 68, 4⟩ := by decide +kernel

/-- N1835's edge certificate. -/
def n1835Edge : EdgeCert :=
  ⟨4, 1, 3, [3], [0, 0, 12],
    [⟨[[0, 0, 1], [0, 0, 1]], [[0, 0, 9], [0, 0, 16]],
        [[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 0]]⟩,
      ⟨[[0, 4, 1], [0, 0, 1]], [[0, 0, 9], [0, 0, 16]],
        [[0, 0, 0], [0, 1, 12], [1, 0, 0], [1, 1, 12]]⟩,
      ⟨[[4, 0, 1], [0, 0, 1]], [[0, 0, 9], [0, 0, 16]],
        [[0, 0, 0], [0, 1, 0], [1, 0, 12], [1, 1, 12]]⟩,
      ⟨[[4, 4, 1], [0, 0, 1]], [[0, 0, 9], [0, 0, 16]],
        [[0, 0, 0], [0, 1, 12], [1, 0, 12], [1, 1, 0]]⟩],
    [2, 2, 12], 24, 8, [[1], [0, 1], [0, 0, 1]], [[1], [0, 1], [0, 0, 1]]⟩

-- the row's certificate passes; broken kernels are refused
example : (⟨n1835Edge, [12], [[0, 0, 1]], [[0, 0, 1]],
    [[0, 0, 0], [0, 0, 12], [0, 1, 0], [0, 1, 12], [1, 0, 0], [1, 0, 12], [1, 1, 0], [1, 1, 12]]⟩ :
    BlockCert).Ok ⟨1835, [2, 2, 24], 80, 16⟩ := by decide +kernel
example : ¬ (⟨n1835Edge, [12], [[0, 0, 1]], [[0, 0, 1]],
    [[0, 0, 0], [0, 0, 6], [0, 1, 0], [0, 1, 12], [1, 0, 0], [1, 0, 12], [1, 1, 0], [1, 1, 12]]⟩ :
    BlockCert).Ok ⟨1835, [2, 2, 24], 80, 16⟩ := by decide +kernel
example : ¬ (⟨n1835Edge, [12], [[0, 0, 1]], [[0, 0, 1]],
    [[0, 0, 0], [0, 0, 12], [0, 1, 0], [0, 1, 12], [1, 0, 0], [1, 0, 12], [1, 1, 0]]⟩ :
    BlockCert).Ok ⟨1835, [2, 2, 24], 80, 16⟩ := by decide +kernel

end SignedDifferenceSets.EdgeBlocksTests
