module

public import SignedDifferenceSets.General.HalvedJoin
public import SignedDifferenceSets.Answer.N131

/-!
# Tests for prop. halvedjoin in general form (`General/HalvedJoin.lean`)

Control: N131's `(32, 20, 4)` set on `ℤ₂ × ℤ₁₆` (object O13) with `H = ℤ₁₆ × 0`
(`ψ(a, b) = b`, `J = 3`, `c = 2`), `ε(a, b) = a`, `u = (1, 0)`; `n = 16 = 4 m²` with `m = 2`,
`s = 12 = 2 · 6`, `Q = 8`, `t = 4`, `K₁ = K₂ = 10`. Every hypothesis holds, so the halved twist
`Z₂` on `ℤ₈ × 0` exists with sum `±2` and values in `[−2, 2]`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralHalvedJoin

/-- The group. -/
abbrev G := ZMod 2 × ZMod 16

/-- `ψ(a, b) = b` onto `ℤ₁₆ × 0`. -/
def ψ : G →+ ZMod (2 ^ 3 * 2) × ZMod 1 :=
  AddMonoidHom.mk' (fun x => (((x.2.val : ℕ) : ZMod (2 ^ 3 * 2)), 0)) (by decide +kernel)

/-- `ε(a, b) = a`. -/
def ε : G →+ ZMod 2 := AddMonoidHom.fst _ _

/-- The halved twist of N131's set. -/
example : ∃ Z₂ : ZMod (2 ^ 3) × ZMod 1 → ℤ, (∑ y, Z₂ y = 2 ∨ ∑ y, Z₂ y = -2) ∧
    ∀ y, |Z₂ y| ≤ 2 := by
  obtain ⟨-, Z₂, -, -, hd₂, hs₂, -⟩ := General.HalvedJoin.exists_halfPair (J := 3) (i := 1)
    (c := 2) (s := 12) (s₂ := 6) (m := 2) (Q := 8) (t := 4) (K₁ := 10) (K₂ := 10)
    Answer.N131.isSDS (ψ := ψ) (by unfold Function.Surjective; decide +kernel)
    (by simp [Fintype.card_prod, ZMod.card]) one_pos (fun _ => Subsingleton.elim _ _)
    (by norm_num) ε (u := (1, 0)) (by decide) (by decide)
    (by norm_num [Fintype.card_prod, ZMod.card]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Z₂, hs₂, fun y => by exact_mod_cast hd₂.bound y⟩

end SignedDifferenceSets.Tests.GeneralHalvedJoin
