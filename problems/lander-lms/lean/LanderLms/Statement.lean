module

public import Mathlib

/-!
# Lander's conjecture, the open case p = 2: the goal

A `(v, k, λ)` difference set in a finite abelian group `G` of order `v` is a `k`-subset `D`
such that every `g ≠ 0` is a difference `a - b` of elements of `D` in exactly `λ` ways.
Leung, Ma and Schmidt (Des. Codes Cryptogr. 56 (2010), Thm 1.3) leave open the difference
sets of order `n = 4 ^ t`, `t ≥ 3`, with Sylow 2-subgroup `ℤ₂`. After complementing, these
form one family: `λ = 2m` with `m ∣ 4 ^ t - 1`, `k = n + 2m`, `v = 2w` with
`w = 4 ^ (t - 1) * ((4 ^ t - 1) / m) + 4 ^ t + m`. As `w` is odd, every group of order `v`
has Sylow 2-subgroup `ℤ₂`.

Goal: for every `t ≥ 3` and every such `m`, no abelian group of order `v` contains such a
difference set. Pending the user's approval.
-/

@[expose] public section

namespace LanderLms

/-- `D` is a difference set with `k` elements and `λ = lam` in `G`: every nonzero `g` is a
difference `a - b` with `a, b ∈ D` in exactly `lam` ways. -/
def IsDiffSet {G : Type*} [AddCommGroup G] [DecidableEq G] (D : Finset G) (k lam : ℕ) : Prop :=
  D.card = k ∧ ∀ g : G, g ≠ 0 → ((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card = lam

/-- Half the group order `w` of the family member `(t, m)`. -/
def halfOrder (t m : ℕ) : ℕ := 4 ^ (t - 1) * ((4 ^ t - 1) / m) + 4 ^ t + m

/-- The open case: for `t ≥ 3` and `m ∣ 4 ^ t - 1`, no finite abelian group of order
`2 * halfOrder t m` contains a difference set with `k = 4 ^ t + 2m` and `λ = 2m`. -/
def Goal : Prop :=
  ∀ t m : ℕ, 3 ≤ t → m ∣ 4 ^ t - 1 →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G = 2 * halfOrder t m →
      ¬ ∃ D : Finset G, IsDiffSet D (4 ^ t + 2 * m) (2 * m)

end LanderLms
