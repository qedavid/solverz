module

public import SignedDifferenceSets.InertiaDescent

/-!
# Tests of the inertia descent with `n = p` (`InertiaDescent`, `InertiaRows`)

A kill as the rows state it; controls on known sets just outside the hypotheses (the row
predicate refuses them, and the `a = 3` set N212 has the structure the proof derives, which only
the integrality step at `a = 1` refutes); the lemma on `ZMod p` needs `e` odd (the Legendre
symbol meets it for `e = 2`); broken certificates the row predicate refuses.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.InertiaDescent

open SignedDifferenceSets.InertiaDescent

/-- N69993, (497, 81, 10) in C₄₉₇, `n = 71`: `ZMod 497 = ZMod (71 · 7)`, `t = 78` (`7` is a
primitive root mod 71, `78 ≡ 1 mod 7`), `w = 12`. -/
example : ¬ HasSDS (ZMod 497) 81 10 :=
  not_hasSDS_of_inertiaRow (ms := [497]) (A := [1]) (P := [1]) (M := 497) (c := 1) (p := 71)
    (e := 7) (t := 78) (w := 12) (by decide +kernel) _

/-! ### Controls -/

/-- The Paley set (7, 6, −1) in C₇: the quadratic character. -/
def paley7 (x : ZMod 7) : SignType :=
  if x = 0 then 0 else if x = 1 ∨ x = 2 ∨ x = 4 then 1 else -1

-- N8-type Paley sets exist (`n = 7` prime) and the predicate refuses them: no factor `e > 1`.
example : IsSDS 6 (-1) paley7 := by
  unfold IsSDS
  decide +kernel

example : ¬ InertiaRow [7] [1] [1] 7 1 6 (-1) 7 1 3 1 := by decide +kernel

/-- N212, (39, 30, 3) in C₃₉ (`objects/O108.txt`), `n = 27 = 3³`. -/
def n212 : List ℤ :=
  [1, 0, 1, -1, 0, 1, -1, 1, 1, -1, 0, 1, 1, 1, 1, -1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, 1, -1,
    0, 1, 1, 0, 1, 1, 1, 1, 1, 1, -1]

/-- The set `n212` as a sign function. -/
def n212Sign (x : ZMod 39) : SignType :=
  if x.val ∈ [0, 2, 5, 7, 8, 11, 12, 13, 14, 20, 21, 24, 26, 29, 30, 32, 33, 34, 35, 36, 37] then 1
  else if x.val ∈ [3, 6, 9, 15, 17, 18, 23, 27, 38] then -1 else 0

example : IsSDS 30 3 n212Sign := by
  unfold IsSDS
  decide +kernel

-- The integer list is the same set.
example : ∀ x : ZMod 39, (n212Sign x : ℤ) = n212.getD x.val 0 := by decide +kernel

-- The predicate refuses it (`k − λ = 27` is not the prime `3`).
example : ¬ InertiaRow [39] [1] [1] 39 1 30 3 3 13 14 1 := by decide +kernel

/-- `F = D(· + 1)` for N212. -/
def n212F (x : ZMod 39) : ℤ := n212.getD (x + 1).val 0

/-- Coset sums over `3 (y − x) = 0` (the class of `x` in `ZMod 13`). -/
def n212CE (x : ZMod 39) : ℤ := ∑ y : ZMod 39, if (3 : ZMod 39) * (y - x) = 0 then n212F y else 0

/-- Coset sums over `13 (y − x) = 0` (the class of `x` in `ZMod 3`). -/
def n212CP (x : ZMod 39) : ℤ := ∑ y : ZMod 39, if (13 : ZMod 39) * (y - x) = 0 then n212F y else 0

-- The structure the proof derives when `(ε, z) ≠ (1, 0)`: at every `x` with `e x = 0`,
-- `e cE(x) = m F(x) − (p cP(0) − s)` (here `s = 12`, `cP(0) = 4 = s / p`). For `a = 1` the
-- integrality step (`false_of_contract_e`) refutes this; for `a = 3` it holds, the fibre being
-- a planar (13, 4, 1) set.
example : ∀ x : ZMod 39, (13 : ZMod 39) * x = 0 →
    13 * n212CE x = 39 * n212F x - (3 * n212CP 0 - 12) := by decide +kernel

-- A broken copy of the identity is refused: `F` read off the fibre shifted by `3`.
example : ¬ ∀ x : ZMod 39, (13 : ZMod 39) * x = 0 →
    13 * n212CE x = 39 * n212F (x + 3) - (3 * n212CP 0 - 12) := by decide +kernel

/-- The quadratic character of `ZMod 7` as an integer function. -/
def leg7 (x : ZMod 7) : ℤ := (paley7 x : ℤ)

-- `false_of_contract_p` needs `e` odd: the Legendre symbol has autocorrelation `7 [d = 0] − 1`
-- and `2 ∣ L(3 a) − L(a)` everywhere (`3` a primitive root mod 7).
example : ∀ d : ZMod 7, ∑ a, leg7 a * leg7 (a + d) = (if d = 0 then (7 : ℤ) else 0) + (-1) := by
  decide

example : ∀ a : ZMod 7, (2 : ℤ) ∣ leg7 (3 * a) - leg7 a := by decide

/-! ### Broken certificates for N69993 -/

-- `t = 79` (`79 ≢ 1 mod 7`).
example : ¬ InertiaRow [497] [1] [1] 497 1 81 10 71 7 79 12 := by decide +kernel

-- `t = 120` (`120 ≡ 49 = 7² mod 71`, not a primitive root), with its `w = 37`.
example : ¬ InertiaRow [497] [1] [1] 497 1 81 10 71 7 120 37 := by decide +kernel

-- `w = 13`.
example : ¬ InertiaRow [497] [1] [1] 497 1 81 10 71 7 78 13 := by decide +kernel

-- `p`, `e` swapped (`k − λ = 71 ≠ 7`).
example : ¬ InertiaRow [497] [1] [1] 497 1 81 10 7 71 78 12 := by decide +kernel

-- `c = 2` misses `v = c M`; `λ = 11` gives `n = 70`.
example : ¬ InertiaRow [497] [1] [1] 497 2 81 10 71 7 78 12 := by decide +kernel

example : ¬ InertiaRow [497] [1] [1] 497 1 81 11 71 7 78 12 := by decide +kernel

end SignedDifferenceSets.Tests.InertiaDescent
