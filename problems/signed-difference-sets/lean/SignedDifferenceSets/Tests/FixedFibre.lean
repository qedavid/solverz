module

public import SignedDifferenceSets.FixedFibre

/-!
# Tests for the fixed-fibre squeeze (G2 angles A and B)

Controls of G2's shape with a set (`exists`) must pass the checks: O215 (160, 40, 4) on
`Z₂ × Z₈₀` (`C₂² × Z₅`, `c = 8`, `t = 3`, `f = 4`, `s = 26`), O130 (80, 50, 14) on `Z₄ × Z₂₀`
(`c = 4`, `s = 34`) and O95 (20, 11, 2) on `Z₂₀` (A2's domain: `20 − 14 + 2 < 9`; `r = 1`,
`c = 2`, `√n = 3`, `s = 7`). Broken certificates are refused: N7448 without the parity, a wrong
cycle length, a wrong `t⁻¹`, and N24950 checked by squares only.
-/

namespace SignedDifferenceSets.FixedFibre

-- `exists` controls: the checks must not rule out their fixed fibres
example : exact2Check 8 4 6 26 true = false := by decide +kernel
example : exact2Check 4 4 6 34 true = false := by decide +kernel
example : sqCheck 1 2 4 3 7 false = false := by decide +kernel

-- O95 meets every other part of `G2Cert.Ok`; only the check fails
example : ¬ (G2Cert.Ok ⟨[20], 11, 2, 3, 2, 1, 7, 3, [[1]], [1], 5, [[5]], [16], 2, 4, [1], 2,
    false, 0, false⟩) := by decide +kernel

-- broken inputs: no parity for N7448, wrong `f`, wrong `t⁻¹`, squares only for N24950
example : sqCheck 4 1 5 6 138 false = false := by decide +kernel
example : exact2Check 4 9 10 218 false = false := by decide +kernel
example : sqCheck 2 4 9 10 218 true = false := by decide +kernel
example : ¬ (G2Cert.Ok ⟨[2, 2, 2, 22], 144, 108, 3, 2, 4, 138, 6,
    [[1], [0, 1], [0, 0, 1], [0, 0, 0, 1]], [0, 0, 0, 1], 11,
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 11]],
    [0, 0, 0, 12], 1, 4, [1, 2], 4, true, 5, false⟩) := by decide +kernel
example : ¬ (G2Cert.Ok ⟨[2, 2, 2, 22], 144, 108, 3, 2, 4, 138, 6,
    [[1], [0, 1], [0, 0, 1], [0, 0, 0, 1]], [0, 0, 0, 1], 11,
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 11]],
    [0, 0, 0, 12], 1, 5, [1, 2], 5, true, 5, false⟩) := by decide +kernel

-- the good certificate of N7448 passes
example : G2Cert.Ok ⟨[2, 2, 2, 22], 144, 108, 3, 2, 4, 138, 6,
    [[1], [0, 1], [0, 0, 1], [0, 0, 0, 1]], [0, 0, 0, 1], 11,
    [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 11]],
    [0, 0, 0, 12], 1, 5, [1, 2], 4, true, 5, false⟩ := by decide +kernel

end SignedDifferenceSets.FixedFibre
