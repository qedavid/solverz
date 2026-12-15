module

public import SignedDifferenceSets.LineBudgets
public import SignedDifferenceSets.SetRows.Big.Part06

/-!
# Tests for S8′'s line budgets (`LineBudgets.lean`)

Control: O291, the (225, 161, 17) SDS on `ZMod 15 × ZMod 15` (row N12617, checked in
`SetRows.Big.Part06`; `n = 144`, `n′ = 16`, `W = ZMod 5 × ZMod 5`). Every hypothesis of
`not_hasSDS_data` but the row check holds on its data; on the set itself every coset sum is
divisible by `3`, a coset with sum `±6` has support `≤ 6`, and both classes' line sums are
congruent mod `3` in each coset (what the theorem derives). The row check does not fire on the
13 `exists` rows in scope (R79: N19 … N12617), and fires on N3415.
Refusals: O82, the (72, 40, 4) SDS on `ZMod 3 × ZMod 24` (`3` not self-conjugate mod `8`): the
hypothesis `d ∣ 3^i + 1` fails for every `i`, and its line sums break Ma's congruence;
a map with a repeated `U`-coordinate is not onto; a corrupted preimage fails `SurjCert`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.LineBudgets

open SignedDifferenceSets.LineBudgets

/-! ### The control O291 (N12617) -/

/-- `Φ = (x₁ mod 3, x₂ mod 3, x₁ mod 5, x₂ mod 5)` and its preimages. -/
theorem hyps291 : MapOk [15, 15] [3, 3, 5, 5] [[1, 0], [0, 1], [1, 0], [0, 1]] ∧
    SurjCert [15, 15] [3, 3, 5, 5] [[1, 0], [0, 1], [1, 0], [0, 1]]
      [[10, 0], [0, 10], [6, 0], [0, 6]] ∧
    (3 : ℤ) ^ 2 ∣ (161 : ℤ) - 17 ∧ (∀ d ∈ [5, 5], d ∣ 3 ^ 2 + 1) ∧
    [15, 15].prod = 9 * [5, 5].prod ∧
    ((63 : ℕ) : ℤ) ^ 2 = 161 + 17 * (9 * (([5, 5].prod : ℕ) : ℤ) - 1) := by
  refine ⟨by decide, by decide +kernel, by norm_num, by decide, by norm_num, by norm_num⟩

/-- `ρ` on the control. -/
def ρ291 : Grp [15, 15] →+ Grp [5, 5] := linMap [15, 15] [5, 5] [[1, 0], [0, 1]] (by decide)

/-- The control's two classes. -/
def ψ291 (j : Fin 2) : Grp [15, 15] →+ Grp [3, 5, 5] :=
  linMap [15, 15] [3, 5, 5] [if j = 0 then [1, 0] else [0, 1], [1, 0], [0, 1]]
    (by fin_cases j <;> decide)

/-- On O291 each coset sum is `3 Δ`, and `|Δ| = 2` comes with support `≤ 6`. -/
theorem cosets291 : ∀ w : Grp [5, 5], (3 : ℤ) ∣ contract ρ291 SetRows.N12617.sds w ∧
    (contract ρ291 SetRows.N12617.sds w = 6 ∨ contract ρ291 SetRows.N12617.sds w = -6 →
      ((fibre ρ291 w).filter fun x => SetRows.N12617.sds x ≠ 0).card ≤ 6) := by
  decide +kernel

/-- On O291 both classes' line sums are congruent mod `3` within each coset (Ma's step). -/
theorem lines291 : ∀ j : Fin 2, ∀ a b : ZMod 3, ∀ w : Grp [5, 5],
    (3 : ℤ) ∣ contract (ψ291 j) SetRows.N12617.sds (a, w) -
      contract (ψ291 j) SetRows.N12617.sds (b, w) := by
  decide +kernel

/-- The row check does not fire on the 13 `exists` rows in scope (R79's list). -/
theorem not_excluded_exists :
    excluded 2 13 4 9 = false ∧ excluded 4 11 2 9 = false ∧ excluded 5 37 1 9 = false ∧
    excluded 7 47 11 27 = false ∧ excluded 8 40 4 18 = false ∧ excluded 16 38 2 18 = false ∧
    excluded 16 42 6 30 = false ∧ excluded 25 161 17 63 = false := by
  decide +kernel

/-- It fires on N3415 (126, 100, 64), `|W| = 14`, `s = 90`. -/
theorem excluded_N3415 : excluded 14 100 64 90 = true := by decide +kernel

/-! ### Refusals -/

/-- The plus points of `objects/O82.txt`. -/
def plus82 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 8), (0, 11), (0, 12), (0, 16), (0, 22), (0, 23), (1, 7), (1, 8), (1, 12),
    (1, 16), (1, 18), (1, 19), (1, 20), (1, 21), (2, 0), (2, 2), (2, 4), (2, 6), (2, 7), (2, 10),
    (2, 11), (2, 14), (2, 16), (2, 18), (2, 19), (2, 22), (2, 23)]

/-- Its minus points. -/
def minus82 : List (ℕ × ℕ) :=
  [(0, 4), (0, 10), (0, 13), (0, 20), (1, 0), (1, 4), (1, 6), (1, 9), (2, 3), (2, 12), (2, 15)]

/-- O82 as a sign function. -/
def D82 (x : Grp [3, 24]) : SignType :=
  if (x.1.val, x.2.val) ∈ plus82 then 1 else if (x.1.val, x.2.val) ∈ minus82 then -1 else 0

theorem isSDS_D82 : IsSDS 40 4 D82 := by
  unfold IsSDS; decide +kernel

/-- `3^i ≢ −1 (mod 8)`: O82's group fails the self-conjugacy hypothesis for every `i`. -/
theorem selfConj_refused (i : ℕ) : ¬ 8 ∣ 3 ^ i + 1 := by
  have h : 3 ^ i % 8 = 1 ∨ 3 ^ i % 8 = 3 := by
    induction i with
    | zero => left; rfl
    | succ i ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> simp
  omega

/-- O82's two classes (`x₁`, `x₂ mod 3`, then `x₂ mod 8`). -/
def ψ82 (j : Fin 2) : Grp [3, 24] →+ Grp [3, 8] :=
  linMap [3, 24] [3, 8] [if j = 0 then [1, 0] else [0, 1], [0, 1]] (by fin_cases j <;> decide)

/-- Without the hypothesis Ma's step fails: on O82 some class has line sums in one coset that
are not congruent mod `3`. -/
theorem lines82_refused : ¬ ∀ j : Fin 2, ∀ a b : ZMod 3, ∀ w : ZMod 8,
    (3 : ℤ) ∣ contract (ψ82 j) D82 (a, w) - contract (ψ82 j) D82 (b, w) := by
  decide +kernel

/-- A map with the first `U`-coordinate twice is not onto `ZMod 3 × ZMod 3 × W`. -/
theorem dup_not_onto : ∀ x : Grp [15, 15],
    linMap [15, 15] [3, 3, 5, 5] [[1, 0], [1, 0], [1, 0], [0, 1]] (by decide) x ≠
      Grp.ofList [3, 3, 5, 5] [0, 1, 0, 0] := by
  decide +kernel

/-- A corrupted preimage fails `SurjCert`. -/
theorem surjCert_refused : ¬ SurjCert [3, 42] [3, 3, 14] [[1, 0], [0, 1], [0, 1]]
    [[1, 0], [0, 27], [0, 15]] := by
  decide +kernel

end SignedDifferenceSets.Tests.LineBudgets
