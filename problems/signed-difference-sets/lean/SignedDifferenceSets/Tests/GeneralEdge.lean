module

public import SignedDifferenceSets.General.Edge
public import SignedDifferenceSets.Answer.N131

/-!
# Tests for thm. edge and cor. edgeblocks in general form (`General/Edge.lean`)

On `G = ℤ₂ × ℤ₁₆` (`U = G`, `n = 16 = 4²`, `j = 4`, `V = 0` as `ZMod 1`) the two maps
`π₀(a, b) = b` and `π₁(a, b) = 8a + b` onto `ℤ₁₆` send `h = (0, 8)` to `8` and their kernels
`{(a, 0)}`, `{(0, 0), (1, 8)}` satisfy `(1 − [h]) (K₀ + K₁) = 2 (1 − [h])`; both
`K_i ∪ (K_i + h)` are the kernel of `χ(a, b) = b mod 8`.

- `IsSDS.two_dvd_sub_of_edge` holds on N131's `(32, 20, 4)` set (object O13); its conclusion
  fails for `h' = (0, 4)`, so it is not empty.
- `IsSDS.le_of_edgeBlocks` excludes `(32, 28, 12)` (`s = 20`): `400 > (8 − 2) · 64`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.GeneralEdge

/-- The group. -/
abbrev G := ZMod 2 × ZMod 16

/-- The quotient `ℤ_(2^j) × V`, `j = 4`, `V = 0`. -/
abbrev H := ZMod (2 ^ 3 * 2) × ZMod 1

/-- `π₀(a, b) = b`. -/
def π₀ : G →+ H :=
  AddMonoidHom.mk' (fun x => (((x.2.val : ℕ) : ZMod (2 ^ 3 * 2)), 0)) (by decide +kernel)

/-- `π₁(a, b) = 8a + b`. -/
def π₁ : G →+ H :=
  AddMonoidHom.mk' (fun x => (((8 * x.1.val + x.2.val : ℕ) : ZMod (2 ^ 3 * 2)), 0))
    (by decide +kernel)

/-- The two maps. -/
def π : Fin 2 → G →+ H := ![π₀, π₁]

/-- `χ(a, b) = b mod 8`. -/
def χ : G →+ ZMod 8 := AddMonoidHom.mk' (fun x => ((x.2.val : ℕ) : ZMod 8)) (by decide +kernel)

theorem surj_π : ∀ w, Function.Surjective (π w) := by
  intro w
  fin_cases w <;> (unfold Function.Surjective; decide +kernel)

theorem card_G : Fintype.card G = 2 * Fintype.card H := by
  simp [Fintype.card_prod, ZMod.card]

theorem hid : ∀ t, ∑ w, ((if π w t = 0 then 1 else 0) -
    (if π w (t - (0, 8)) = 0 then 1 else 0) : ℤ) =
      ((2 : ℕ) : ℤ) * ((if t = 0 then 1 else 0) - (if t = (0, 8) then 1 else 0)) := by
  decide +kernel

/-! ### `IsSDS.two_dvd_sub_of_edge` -/

/-- On N131's set: `D(x + h) ≡ D(x) (mod 2)`. -/
example (x : G) : (2 : ℤ) ∣ Answer.N131.sds (x + (0, 8)) - Answer.N131.sds x :=
  General.IsSDS.two_dvd_sub_of_edge (J := 3) (i := 1) (b := 2) (c := 2) π surj_π card_G one_pos
    (fun _ => Subsingleton.elim _ _) (by norm_num) (0, 8) (by decide +kernel) (by norm_num) hid
    Answer.N131.isSDS x

/-- The congruence fails along `(0, 4)`. -/
example : ¬ ∀ x : G, (2 : ℤ) ∣ Answer.N131.sds (x + (0, 4)) - Answer.N131.sds x := by
  decide +kernel

/-! ### `IsSDS.le_of_edgeBlocks` -/

/-- `(32, 28, 12)` is excluded: `28 + 12 · 31 = 400 > (8 − 2)(28 + 12 · 3) = 384`. -/
example : ¬ HasSDS G 28 12 := by
  rintro ⟨D, hD⟩
  have h := General.IsSDS.le_of_edgeBlocks (J := 3) (i := 1) (b := 2) π surj_π card_G one_pos
    (fun _ => Subsingleton.elim _ _) (by norm_num) (0, 8) (by decide) (by decide +kernel)
    (by norm_num) hid χ (by unfold Function.Surjective; decide +kernel) (by decide +kernel) hD
  simp [Fintype.card_prod, ZMod.card] at h

end SignedDifferenceSets.Tests.GeneralEdge
