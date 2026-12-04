module

public import SignedDifferenceSets.DividedDescent

/-!
# Tests for descent D (R90)

Controls: N16017 `(250, 106, 6)` on `C₅ × C₅ × C₁₀` divides onto `C₅³` with `m = 2` and its
certificate holds with the divided row `(125, 28, 3)` (N3242, which exists), so D-sds leaves
it open as it must; N44565's certificate holds. Broken inputs are refused: a wrong `λ'`, a `b`
in the wrong class, a `b` whose box misses a value, an exponent `i` with `q^i ≢ −1`; for
C56 ∘ D a non-self-conjugate `q = 2` mod 21 and a wrong `n`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

open DividedDescent

-- N16017: the certificate holds; its divided row (125, 28, 3) exists (N3242)
example : DescRow [5, 5, 10] [5, 5, 5] [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    [[1, 0, 0], [0, 1, 0], [0, 0, 1]] 2 106 6 2 2 1 25 40 0 28 3 := by decide +kernel

-- N44565: the certificate holds
example : DescRow [10, 40] [10, 10] [[1, 0], [0, 1]] [[1, 0], [0, 1]] 4 247 22 3 2 1 25 95
    (-1) 67 42 := by decide +kernel

-- refused: a wrong `λ'`
example : ¬ DescRow [10, 40] [10, 10] [[1, 0], [0, 1]] [[1, 0], [0, 1]] 4 247 22 3 2 1 25 95
    (-1) 68 43 := by decide +kernel
-- refused: `b = 0` is in the wrong class mod 3
example : ¬ DescRow [10, 40] [10, 10] [[1, 0], [0, 1]] [[1, 0], [0, 1]] 4 247 22 3 2 1 25 95
    0 67 42 := by decide +kernel
-- refused: `b = 2` leaves `−4` out of the box
example : ¬ DescRow [10, 40] [10, 10] [[1, 0], [0, 1]] [[1, 0], [0, 1]] 4 247 22 3 2 1 25 95
    2 67 42 := by decide +kernel
-- refused: `3^1 ≢ −1 (mod 10)`
example : ¬ DescRow [10, 40] [10, 10] [[1, 0], [0, 1]] [[1, 0], [0, 1]] 4 247 22 3 1 1 25 95
    (-1) 67 42 := by decide +kernel

-- N44080: the certificate holds
example : InertiaDescRow [399] [1] [1] 21 19 206 31 7 3 10 4 5 3 1 := by decide +kernel
-- refused: `2` is not self-conjugate mod 21
example : ¬ InertiaDescRow [399] [1] [1] 21 19 206 31 7 3 10 4 2 3 1 := by decide +kernel
-- refused: `n = 176 ≠ 7 · 5²`
example : ¬ InertiaDescRow [399] [1] [1] 21 19 207 31 7 3 10 4 5 3 1 := by decide +kernel

end SignedDifferenceSets.Tests
