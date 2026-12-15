module

public import SignedDifferenceSets.TwoTorsion

/-!
# Tests for H2

No SDS with parameters (256, 246, 182) is known, so the controls test the pieces. The basis
check accepts N17823's four elements of order 2 and refuses a dependent basis and one with an
element of order 4; the character `chi` is a homomorphism to `±1` summing to `0`; and the
pattern-B identity fails at some `u ≠ 0` for a sample `S`, as `patternB_false` says it must.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests

open TwoTorsion

/-- N17823's basis of `(ZMod 2)⁴` in `ZMod 2 × ZMod 2 × ZMod 2 × ZMod 32`. -/
def b17823 : Fin 4 → ZMod 2 × ZMod 2 × ZMod 2 × ZMod 32 :=
  ![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 16)]

example : ∀ i, b17823 i + b17823 i = 0 := by decide

example : ∀ v : V, (∑ i, if v i = 0 then 0 else b17823 i) = 0 → v = 0 := by decide

-- refused: the third vector is the sum of the first two
example : ¬ ∀ v : V, (∑ i, if v i = 0 then 0 else
    (![(1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 16)] :
      Fin 4 → ZMod 2 × ZMod 2 × ZMod 2 × ZMod 32) i) = 0 → v = 0 := by decide

-- refused: `(0, 0, 0, 8)` has order 4
example : ¬ ∀ i, (![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 8)] :
    Fin 4 → ZMod 2 × ZMod 2 × ZMod 2 × ZMod 32) i +
      (![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 8)] :
        Fin 4 → ZMod 2 × ZMod 2 × ZMod 2 × ZMod 32) i = 0 := by decide

example : ∀ i : Fin 4, ∀ a b : V, chi i (a + b) = chi i a * chi i b := by decide

example : ∀ i : Fin 4, ∑ v, chi i v = 0 := by decide

/-- A sample of pattern B's `S`: the eight vectors with first coordinate `1`. -/
def sB (v : V) : ℤ := if v 0 = 1 then 1 else 0

-- `S` misses `6` at some `u ≠ 0` for each `v₀ ≠ 0`
example : ∀ v₀ : V, v₀ ≠ 0 → ∃ u : V, u ≠ 0 ∧
    ∑ v, sB v * sB (v + u) + 2 * (if u = v₀ then 1 else 0) + 4 * sB u ≠ 6 := by decide

end SignedDifferenceSets.Tests
