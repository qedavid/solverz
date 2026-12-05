module

public import SignedDifferenceSets.EdgeSplit
public import SignedDifferenceSets.Answer.N131
public import SignedDifferenceSets.SetRows.Part03

/-!
# Tests for edge splitting (G6 angle A, R76)

`exists` controls at the edge: N131 (32, 20, 4) on `Z₂ × Z₁₆` (O13, `j = 4`, `m = 2`) and N3545
(128, 68, 4) on `Z₂² × Z₃₂` (O161, `j = 5`, `m = 4`). Their certificates fit, halving their sets
gives sets `(16, 6, 2)` and `(64, 18, 2)` (`EdgeCert.hasSDS_half`), and E1 does not fire
(`s' = k'` and `s' = 12 < 18`). Broken certificates are refused: a map dropped (A1 fails), `h`
off `2^(j−1) U`, a wrong kernel element, a map not sending `h` to `(r, 0)`.
-/

@[expose] public section

namespace SignedDifferenceSets.EdgeSplitTests

/-- N131's edge certificate. -/
def n131Cert : EdgeCert :=
  ⟨8, 1, 2, [1], [0, 8],
    [⟨[[0, 1], []], [[0, 1], [0, 0]], [[0, 0], [1, 0]]⟩,
      ⟨[[8, 1], []], [[0, 1], [0, 0]], [[0, 0], [1, 8]]⟩],
    [2, 8], 6, 2, [[1], [0, 1]], [[1], [0, 1]]⟩

/-- N3545's edge certificate. -/
def n3545Cert : EdgeCert :=
  ⟨16, 1, 3, [1], [0, 0, 16],
    [⟨[[0, 0, 1], []], [[0, 0, 1], [0, 0, 0]], [[0, 0, 0], [0, 1, 0], [1, 0, 0], [1, 1, 0]]⟩,
      ⟨[[0, 16, 1], []], [[0, 0, 1], [0, 0, 0]], [[0, 0, 0], [0, 1, 16], [1, 0, 0], [1, 1, 16]]⟩,
      ⟨[[16, 0, 1], []], [[0, 0, 1], [0, 0, 0]], [[0, 0, 0], [0, 1, 0], [1, 0, 16], [1, 1, 16]]⟩,
      ⟨[[16, 16, 1], []], [[0, 0, 1], [0, 0, 0]],
        [[0, 0, 0], [0, 1, 16], [1, 0, 16], [1, 1, 0]]⟩],
    [2, 2, 16], 18, 2, [[1], [0, 1], [0, 0, 1]], [[1], [0, 1], [0, 0, 1]]⟩

-- `exists` controls: the certificates fit and halving the known sets gives sets
example : n131Cert.Ok ⟨131, [2, 16], 20, 4⟩ := by decide +kernel
example : n3545Cert.Ok ⟨3545, [2, 2, 32], 68, 4⟩ := by decide +kernel

example : HasSDS (ZMod 2 × ZMod 8) 6 2 :=
  EdgeCert.hasSDS_half (w := ⟨131, [2, 16], 20, 4⟩) (c := n131Cert) (by decide +kernel)
    inferInstance (inferInstance : Fintype (ZMod 2 × ZMod 8)) Answer.N131.hasSDS

example : HasSDS (ZMod 2 × ZMod 2 × ZMod 16) 18 2 :=
  EdgeCert.hasSDS_half (w := ⟨3545, [2, 2, 32], 68, 4⟩) (c := n3545Cert) (by decide +kernel)
    inferInstance (inferInstance : Fintype (ZMod 2 × ZMod 2 × ZMod 16)) SetRows.N3545.hasSDS

-- E1 does not fire on them
example : ¬ ((6 : ℤ) ^ 2 < 6 + 2 * ((16 : ℤ) - 1)) := by decide
example : ¬ ((18 : ℤ) ^ 2 < 18 + 2 * ((64 : ℤ) - 1)) := by decide

-- broken certificates: a map dropped, `h` off the top factor, a wrong kernel element,
-- a map sending `h` to `0`
example : ¬ (EdgeCert.Ok ⟨3545, [2, 2, 32], 68, 4⟩
    { n3545Cert with maps := n3545Cert.maps.take 3 }) := by decide +kernel
example : ¬ (EdgeCert.Ok ⟨131, [2, 16], 20, 4⟩ { n131Cert with h := [1, 0] }) := by decide +kernel
example : ¬ (EdgeCert.Ok ⟨131, [2, 16], 20, 4⟩
    { n131Cert with maps := [⟨[[0, 1], []], [[0, 1], [0, 0]], [[0, 0], [0, 8]]⟩,
      ⟨[[8, 1], []], [[0, 1], [0, 0]], [[0, 0], [1, 8]]⟩] }) := by decide +kernel
example : ¬ (EdgeCert.Ok ⟨131, [2, 16], 20, 4⟩
    { n131Cert with maps := [⟨[[0, 2], []], [[0, 1], [0, 0]], [[0, 0], [1, 0]]⟩,
      ⟨[[8, 1], []], [[0, 1], [0, 0]], [[0, 0], [1, 8]]⟩] }) := by decide +kernel

end SignedDifferenceSets.EdgeSplitTests
