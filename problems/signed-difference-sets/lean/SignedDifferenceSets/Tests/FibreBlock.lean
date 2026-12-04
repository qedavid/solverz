module

public import SignedDifferenceSets.FibreData

/-!
# Tests for the fibre block structure and rules B, M1 (F3)

Control: the (18, 13, 4) SDS on `ZMod 3 × ZMod 6` (`objects/O100.txt`; `U = (ZMod 3)²`,
`V = ZMod 2`, `m = 3`). Its four classes pass `ClsData.Ok`, their bracket is `9 [y = 0]` on
`ker ρ`, the set satisfies the block lemma's conclusion (class 0) and the inversion
formula; rule B does not fire (four order-3 classes for two fibres). Refusals: a class list
without one class fails the bracket identity, a wrong preimage fails `Ok`, and a set changed in
one point fails the block lemma's conclusion.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.FibreBlock

open SignedDifferenceSets.FibreBlock Finset

/-- The (18, 13, 4) SDS of `objects/O100.txt`. -/
def plus18 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 3), (0, 4), (0, 5), (1, 0), (1, 3), (1, 4), (2, 0), (2, 4), (2, 5)]

/-- Its minus points. -/
def minus18 : List (ℕ × ℕ) := [(1, 5), (2, 3)]

/-- The set as a sign function. -/
def D18 (x : Grp [3, 6]) : SignType :=
  if (x.1.val, x.2.val) ∈ plus18 then 1 else if (x.1.val, x.2.val) ∈ minus18 then -1 else 0

theorem isSDS_D18 : IsSDS 13 4 D18 := by
  unfold IsSDS; decide +kernel

/-- The four classes of `U = (ZMod 3)²` (`x₁`, `x₂ mod 3`) over `ρ = x₂ mod 2`. -/
def data18 : Fin 4 → ClsData := ![
  ⟨1, [[0, 1], [0, 1]], [[0, 4], [0, 3]]⟩,
  ⟨1, [[1, 0], [0, 1]], [[1, 0], [0, 3]]⟩,
  ⟨1, [[1, 1], [0, 1]], [[0, 4], [0, 3]]⟩,
  ⟨1, [[1, 2], [0, 1]], [[0, 2], [0, 3]]⟩]

theorem ok18 : ∀ j, (data18 j).Ok [3, 6] 2 [] [[0, 1]] 3 := by decide

/-- `ρ`. -/
def ρ18 : Grp [3, 6] →+ Grp [2] := linMap [3, 6] [2] [[0, 1]] (by decide)

/-- The classes. -/
def cls18 : Fin 4 → Cls (Grp [3, 6]) (Grp [2]) 3 := fun j => (data18 j).toCls (ok18 j)

theorem bracket18 : ∀ y, ρ18 y = 0 → bracket cls18 y = 9 * if y = 0 then 1 else 0 := by
  decide +kernel

/-- The block lemma's conclusion holds for the real set (class `0`). -/
theorem block18 : ∃ h₀ : ZMod (1 * 3) × Grp [2],
    (∀ z, prim 1 3 (icontract (cls18 0).ψ fun x => (D18 x : ℤ)) z =
      3 * if 3 • (z - h₀) = 0 then 1 * (1 - 3 * if z = h₀ then 1 else 0) else 0) ∨
    (∀ z, prim 1 3 (icontract (cls18 0).ψ fun x => (D18 x : ℤ)) z =
      3 * if 3 • (z - h₀) = 0 then -1 * (1 - 3 * if z = h₀ then 1 else 0) else 0) := by
  decide +kernel

/-- Inversion holds for the real set. -/
theorem inversion18 : ∀ h, 9 * (D18 h : ℤ) = icontract ρ18 (fun x => (D18 x : ℤ)) (ρ18 h) +
    ∑ j, ((cls18 j).r : ℤ) * prim (cls18 j).r 3 (icontract (cls18 j).ψ fun x => (D18 x : ℤ))
      ((cls18 j).ψ h) :=
  inversion (by norm_num) cls18 ρ18
    (fun j y => linMap_snd (ok18 j).1 _ (ok18 j).2.2.2.1 y)
    (fun j => (ok18 j).2.2.1) (by decide) bracket18 _

/-- Rule B does not fire: four order-3 classes for two fibres. -/
theorem blocking_count18 :
    ¬ (univ.filter fun j => (data18 j).r = 1).card < Fintype.card (Grp [2]) := by decide

/-- Refused: without its last class the bracket identity fails. -/
theorem bracket_refused : ¬ ∀ y, ρ18 y = 0 →
    bracket (fun j : Fin 3 => cls18 j.castSucc) y = 9 * if y = 0 then 1 else 0 := by
  decide +kernel

/-- Refused: a wrong preimage. -/
theorem ok_refused :
    ¬ (ClsData.mk 1 [[1, 1], [0, 1]] [[0, 1], [0, 3]]).Ok [3, 6] 2 [] [[0, 1]] 3 := by
  decide

/-- Refused: the set changed in one point breaks the block structure (class `0`). -/
theorem block_refused : ¬ ∃ h₀ : ZMod (1 * 3) × Grp [2],
    (∀ z, prim 1 3 (icontract (cls18 0).ψ fun x => (Function.update D18 0 0 x : ℤ)) z =
      3 * if 3 • (z - h₀) = 0 then 1 * (1 - 3 * if z = h₀ then 1 else 0) else 0) ∨
    (∀ z, prim 1 3 (icontract (cls18 0).ψ fun x => (Function.update D18 0 0 x : ℤ)) z =
      3 * if 3 • (z - h₀) = 0 then -1 * (1 - 3 * if z = h₀ then 1 else 0) else 0) := by
  decide +kernel

end SignedDifferenceSets.Tests.FibreBlock
