module

public import SignedDifferenceSets.ConfinementTwo

/-!
# Tests of confinement (`Confinement`, `ConfinementTwo`, `ConfinementRows`)

Kills as the rows state them (`p` odd and `p = 2`); controls: the confined sets `G − 2[0]`
(`n = 4`) on `ZMod 9`, `ZMod 45`, `ZMod 495` (`p = 3`) and `ZMod 24`, `ZMod 224` (`p = 2`) exist,
pass every certificate check (`ConfineCert`, `ConfineTwoCert`) and are refused only by the bound,
which `ZMod 9` meets with equality (the count is sharp); broken certificates the row predicates
refuse.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.Confinement

open SignedDifferenceSets.Confinement

/-- N43544, (396, 231, 6) in C₃₉₆, `n = 225 > (3 + 1) · 44`. -/
example : ¬ HasSDS (ZMod 396) 231 6 :=
  not_hasSDS_of_confineRow (n := 225) (p := 3) (w := 44) (t := 265) (κ := 352) (b0 := 2)
    (R := [(3, 2, 0), (5, 0, 10)])
    (L := [(1, 120, 60), (2, 60, 30), (4, 60, 30), (11, 12, 6), (22, 6, 3), (44, 6, 3)])
    (by decide +kernel)

/-! ### Controls: `G − 2[0]`, an SDS `(v, v, v − 4)` confined onto one coset of `P` -/

/-- `G − 2[0]`: `−1` at `0`, `+1` elsewhere. -/
def minusTwo {m : ℕ} (x : ZMod m) : SignType := if x = 0 then -1 else 1

example : IsSDS 9 5 (minusTwo (m := 9)) := by
  unfold IsSDS minusTwo
  decide +kernel

example : IsSDS 45 41 (minusTwo (m := 45)) := by
  unfold IsSDS minusTwo
  decide +kernel

-- Every certificate check holds for these sets (`t = 4`, `31`, `166`; `2^2`, `2^8`, `2^20`) ...
example : ConfineCert 9 9 5 4 3 1 4 1 1 [(2, 0, 2)] [(1, 6, 3)] := by decide +kernel

example : ConfineCert 45 45 41 4 3 5 31 10 2 [(2, 0, 8)] [(1, 24, 12), (5, 6, 3)] := by
  decide +kernel

example : ConfineCert 495 495 491 4 3 55 166 55 1 [(2, 0, 20)]
    [(1, 240, 120), (5, 60, 30), (11, 24, 12), (55, 6, 3)] := by
  decide +kernel

-- ... and the rows are refused by the bound alone; on `ZMod 9` it holds with equality.
example : ¬ ConfineRow 9 9 5 4 3 1 4 1 1 [(2, 0, 2)] [(1, 6, 3)] := by decide +kernel

example : ((9 / 3 : ℕ) : ℤ) * (3 * 3 - 1) = 3 * (3 - 1) * 4 := by norm_num

example : ¬ ConfineRow 495 495 491 4 3 55 166 55 1 [(2, 0, 20)]
    [(1, 240, 120), (5, 60, 30), (11, 24, 12), (55, 6, 3)] := by
  decide +kernel

/-! ### Broken certificates -/

-- `t = 4`: not `≡ 1 (mod 44)`.
example : ¬ ConfineRow 396 231 6 225 3 44 4 352 2 [(3, 2, 0), (5, 0, 10)]
    [(1, 120, 60), (2, 60, 30), (4, 60, 30), (11, 12, 6), (22, 6, 3), (44, 6, 3)] := by
  decide +kernel

-- `κ = 1`: not `≡ 0 (mod 44)`.
example : ¬ ConfineRow 396 231 6 225 3 44 265 1 2 [(3, 2, 0), (5, 0, 10)]
    [(1, 120, 60), (2, 60, 30), (4, 60, 30), (11, 12, 6), (22, 6, 3), (44, 6, 3)] := by
  decide +kernel

-- `b₀ = 1`: `(t − 1) b₀ ≠ m / p`.
example : ¬ ConfineRow 396 231 6 225 3 44 265 352 1 [(3, 2, 0), (5, 0, 10)]
    [(1, 120, 60), (2, 60, 30), (4, 60, 30), (11, 12, 6), (22, 6, 3), (44, 6, 3)] := by
  decide +kernel

-- The prime `5 ∣ n` has no entry in `R`.
example : ¬ ConfineRow 396 231 6 225 3 44 265 352 2 [(3, 2, 0)]
    [(1, 120, 60), (2, 60, 30), (4, 60, 30), (11, 12, 6), (22, 6, 3), (44, 6, 3)] := by
  decide +kernel

-- A wrong exponent for `5`: `5^9 ≢ t`.
example : ¬ ConfineRow 396 231 6 225 3 44 265 352 2 [(3, 2, 0), (5, 0, 9)]
    [(1, 120, 60), (2, 60, 30), (4, 60, 30), (11, 12, 6), (22, 6, 3), (44, 6, 3)] := by
  decide +kernel

-- Wrong level counts (`ℓ₁`, `c₁` swapped).
example : ¬ ConfineRow 396 231 6 225 3 44 265 352 2 [(3, 2, 0), (5, 0, 10)]
    [(1, 60, 120), (2, 60, 30), (4, 60, 30), (11, 12, 6), (22, 6, 3), (44, 6, 3)] := by
  decide +kernel

/-! ### `p = 2` -/

/-- N12202, (224, 112, 48) in C₂₂₄, `n = 64 > 2 · 4 · 7`. -/
example : ¬ HasSDS (ZMod 224) 112 48 :=
  not_hasSDS_of_confineTwoRow (n := 64) (a := 5) (w := 7) (t := 197) (r := 8) (c := 8) (C := 8)
    (κ := 161) (b0 := 7) (NA := 28) (R := [(2, 5, 0)]) (L := [(1, 96), (7, 16)])
    (by decide +kernel)

example : IsSDS 24 20 (minusTwo (m := 24)) := by
  unfold IsSDS minusTwo
  decide +kernel

-- `G − 2[0]` on `ZMod 24` and `ZMod 224` passes every certificate check ...
example : ConfineTwoCert 24 24 20 4 3 3 13 2 2 2 9 1 12 [(2, 3, 0)] [(1, 8), (3, 4)] := by
  decide +kernel

example : ConfineTwoCert 224 224 220 4 5 7 197 8 8 8 161 7 28 [(2, 5, 0)] [(1, 96), (7, 16)] := by
  decide +kernel

-- ... and is refused by the bound alone.
example : ¬ ConfineTwoRow 24 24 20 4 3 3 13 2 2 2 9 1 12 [(2, 3, 0)] [(1, 8), (3, 4)] := by
  decide +kernel

-- Broken: `t = 5` is not `≡ 1 (mod 7)`.
example : ¬ ConfineTwoRow 224 112 48 64 5 7 5 8 8 8 161 7 28 [(2, 5, 0)] [(1, 96), (7, 16)] := by
  decide +kernel

-- Broken: `C = 16` (`F = 2`), the orbit of `t` misses `x + m/2` at some `x`.
example : ¬ ConfineTwoRow 224 112 48 64 5 7 197 8 8 16 161 7 14 [(2, 5, 0)] [(1, 96), (7, 16)] := by
  decide +kernel

-- Broken: wrong level counts.
example : ¬ ConfineTwoRow 224 112 48 64 5 7 197 8 8 8 161 7 28 [(2, 5, 0)] [(1, 16), (7, 96)] := by
  decide +kernel

end SignedDifferenceSets.Tests.Confinement
