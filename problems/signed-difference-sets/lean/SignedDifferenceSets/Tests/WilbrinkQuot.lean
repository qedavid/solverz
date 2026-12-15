module

public import SignedDifferenceSets.WilbrinkQuot
public import SignedDifferenceSets.Tests.WilbrinkTwo

/-!
# Tests for W2Q (R90)

Controls: O1 (`(7, 3, 1)`) and O75 (`(223, 112, 54)`, signed) meet W2Q's hypotheses on `H = G`
and pass its counts (`W2QFails` refused); `IsSDS.w2q_counts` applies to O1's set. Broken inputs
are refused, each an existing row or set: `2 ∉ M` (N116 `(31, 19, 9)`), `gcd(|H|, n) > 1` (O500
`(343, 99, 1)` onto `C₄₉`), `4 ∣ n` (N982 `(73, 64, 0)`). N12's certificate holds
(`H = C₅`, `c = 3`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

open WilbrinkQuot

-- O1: the hypotheses hold, the counts pass
example : W2QHyp [7] [7] [[1]] [[1]] 1 3 1 := by decide +kernel
example : ¬ W2QFails 7 1 3 1 := by decide +kernel
-- W2Q applies to O1's set: `ω` odd coset sums with `2ω = 6 + 2δ`, `ω ≡ 3 (mod 2)`
example : ∃ δ : ℤ, (δ = 0 ∨ δ = 1) ∧
    2 * ∑ y, contract (AddMonoidHom.id (ZMod 7)) w2O1 y % 2 = 7 - 1 + 2 * δ := by
  obtain ⟨δ, hδ, hcnt, -⟩ := IsSDS.w2q_counts w2O1_isSDS (AddMonoidHom.id _)
    Function.surjective_id (c := 1) (by simp) (by decide) (by decide)
    (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    (fun p hp hpn => Or.inl ⟨1, fun x => by
      have h2 : (p : ℤ) ∣ 2 := by simpa using hpn
      have := Nat.le_of_dvd two_pos (by exact_mod_cast h2)
      have := hp.two_le
      obtain rfl : p = 2 := by omega
      simp⟩)
  exact ⟨δ, hδ, by simpa using hcnt⟩

-- O75: the hypotheses hold, the counts pass
example : W2QHyp [223] [223] [[1]] [[1]] 1 112 54 := by decide +kernel
example : ¬ W2QFails 223 1 112 54 := by decide +kernel

-- refused: `2 ∉ M` (N116 exists)
example : ¬ W2QHyp [31] [31] [[1]] [[1]] 1 19 9 := by decide +kernel
-- refused: `gcd(49, 98) > 1` (O500 exists)
example : ¬ W2QHyp [7, 49] [49] [[0, 1]] [[0, 1]] 7 99 1 := by decide +kernel
-- refused: `4 ∣ n` (N982 exists)
example : ¬ W2QHyp [73] [73] [[1]] [[1]] 1 64 0 := by decide +kernel

-- N12: the certificate holds
example : W2QHyp [15] [5] [[1]] [[1]] 3 8 2 ∧ W2QFails 5 3 8 2 := by decide +kernel

end SignedDifferenceSets.Tests
