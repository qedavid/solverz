module

public import SignedDifferenceSets.General.EPattern

/-!
# Tests for thm. epattern in general form (`General/EPattern.lean`)

`D = (1, 1, 1, −1)` is an SDS `(4, 4, 0)` on `H = ZMod (2^1 * 2) × ZMod 1 ≅ ℤ₄` (`n = 4`, `p = 2`,
`J = 1`, `b = 1`, `n' = 1`, `φ = id`, `c = 1`). On `H/P = ℤ₂` the contraction is `ā = (2, 0)`, so
`Z = (1, 0)`. `ma_exists_epattern` applies, and its clauses force `E = (0, 1, 0, 0)` (`σ = (0, 1)`,
`a = (Z − σ) ∘ π + 2E = (1, −1) ∘ π + 2E`); that `E` meets all of them, and `E = 0` does not.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralEPattern

open SignedDifferenceSets.General SignedDifferenceSets.MaEPattern

instance : NeZero (2 ^ 1 * 2) := ⟨by norm_num⟩

instance : NeZero (2 ^ 1) := ⟨by norm_num⟩

/-- `H = ZMod (2^1 * 2) × ZMod 1`, the paper's `ℤ_{p^j} × K` with `p = j = 2`, `K` trivial. -/
abbrev H := ZMod (2 ^ 1 * 2) × ZMod 1

/-- `π : H → H/P = ZMod (2^1) × ZMod 1`. -/
abbrev proj : H →+ ZMod (2 ^ 1) × ZMod 1 := maQuot (ZMod 1) (2 ^ 1) 2

/-- `D = (1, 1, 1, −1)`. -/
def d (h : H) : SignType := if h.1 = 3 then -1 else 1

theorem isSDS_d : IsSDS 4 0 d := by
  unfold IsSDS
  decide

/-- `Z = ā / 2 = (1, 0)`. -/
def z (y : ZMod (2 ^ 1) × ZMod 1) : ℤ := if y.1 = 0 then 1 else 0

theorem contract_eq_z : ∀ y, contract (proj.comp (AddMonoidHom.id H)) d y = (2 : ℕ) * z y := by
  decide

/-- The hypotheses of `ma_exists_epattern` hold. -/
theorem epattern_d : ∃ E : H → ℤ,
    (∀ h, 0 ≤ E h) ∧ (∀ h, ((2 : ℕ) : ℤ) ^ 1 * E h ≤ 2 * (1 : ℕ)) ∧
      (∀ h, ∃ x ∈ fibre proj (proj h), E x = 0) ∧
      (∀ h, contract (AddMonoidHom.id H) d h =
        z (proj h) - ((2 : ℕ) : ℤ) ^ (1 - 1) * ∑ x ∈ fibre proj (proj h), E x +
          ((2 : ℕ) : ℤ) ^ 1 * E h) ∧
      ∀ u, proj u = 0 → ∀ g, autoCorr E g - autoCorr E (g - u) =
        1 * ((if g = 0 then 1 else 0) - if g = u then 1 else 0) :=
  ma_exists_epattern (p := 2) (J := 1) (i := 1) (b := 1) (c := 1) (n' := 1) (φ := AddMonoidHom.id H)
    Function.surjective_id (one_mul _).symm one_pos (fun _ => Subsingleton.elim _ _)
    (by norm_num) one_pos isSDS_d contract_eq_z

/-- The theorem pins `E` down: `E = (0, 1, 0, 0)`. -/
example : ∃ E : H → ℤ, E (0, 0) = 0 ∧ E (1, 0) = 1 ∧ E (2, 0) = 0 ∧ E (3, 0) = 0 := by
  obtain ⟨E, hE0, -, hz, ha, -⟩ := epattern_d
  refine ⟨E, ?_⟩
  have hs : ∀ h : H, ∑ x ∈ fibre proj (proj h), E x = E h + E (h + maGen (ZMod 1) (2 ^ 1) 2) := by
    intro h
    rw [sum_fibre_maQuot, Finset.sum_range_succ, Finset.sum_range_one, zero_smul, add_zero,
      one_smul]
  have v : ∀ (h h' : H) (a z' : ℤ), h + maGen (ZMod 1) (2 ^ 1) 2 = h' →
      contract (AddMonoidHom.id H) d h = a → z (proj h) = z' → a = z' - (E h + E h') + 2 * E h := by
    intro h h' a z' hh' ha' hz'
    have := ha h
    rw [hs, hh', ha', hz'] at this
    norm_num at this
    linarith
  have w : ∀ h h' : H, h + maGen (ZMod 1) (2 ^ 1) 2 = h' → E h = 0 ∨ E h' = 0 := by
    intro h h' hh'
    obtain ⟨x, hx, hx0⟩ := hz h
    rw [fibre_maQuot] at hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    have ht2 := Finset.mem_range.1 ht
    interval_cases t
    · rw [zero_smul, add_zero] at hx0
      exact Or.inl hx0
    · rw [one_smul, hh'] at hx0
      exact Or.inr hx0
  have e0 := v (0, 0) (2, 0) 1 1 (by decide) (by decide) (by decide)
  have e1 := v (1, 0) (3, 0) 1 0 (by decide) (by decide) (by decide)
  have e2 := v (2, 0) (0, 0) 1 1 (by decide) (by decide) (by decide)
  have e3 := v (3, 0) (1, 0) (-1) 0 (by decide) (by decide) (by decide)
  have w0 := w (0, 0) (2, 0) (by decide)
  have w1 := w (1, 0) (3, 0) (by decide)
  have p1 := hE0 (1, 0)
  have p3 := hE0 (3, 0)
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- `E = (0, 1, 0, 0)` meets every clause. -/
def e (h : H) : ℤ := if h.1 = 1 then 1 else 0

example : (∀ h, 0 ≤ e h) ∧ (∀ h, ((2 : ℕ) : ℤ) ^ 1 * e h ≤ 2 * (1 : ℕ)) ∧
    (∀ h, ∃ x ∈ fibre proj (proj h), e x = 0) ∧
    (∀ h, contract (AddMonoidHom.id H) d h =
      z (proj h) - ((2 : ℕ) : ℤ) ^ (1 - 1) * ∑ x ∈ fibre proj (proj h), e x +
        ((2 : ℕ) : ℤ) ^ 1 * e h) ∧
    ∀ u, proj u = 0 → ∀ g, autoCorr e g - autoCorr e (g - u) =
      1 * ((if g = 0 then 1 else 0) - if g = u then 1 else 0) := by
  decide

/-- `E = 0` fails the decomposition (`a` is not constant on the coset `{1, 3}`). -/
example : ¬ ∀ h, contract (AddMonoidHom.id H) d h =
    z (proj h) - ((2 : ℕ) : ℤ) ^ (1 - 1) * ∑ _x ∈ fibre proj (proj h), (0 : ℤ) +
      ((2 : ℕ) : ℤ) ^ 1 * 0 := by
  decide

end SignedDifferenceSets.Tests.GeneralEPattern
