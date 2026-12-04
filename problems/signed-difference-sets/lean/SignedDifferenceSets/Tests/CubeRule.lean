module

public import SignedDifferenceSets.CubeRuleRows
public import SignedDifferenceSets.SetCheck

/-!
# Tests for the cube rule (R92)

Controls: the Paley sets of GF(27) (27, 13, 6) on Z₃³ (`n = 7`, `j = 2`) and GF(243)
(243, 121, 60) on Z₃⁵ (`n = 61`, `j = 3`) are SDSs, and the rule applied to them proves the bound
`3 · 9^(r − j) ≤ 3^r`, met with equality. O272 (N9959, `n = 37`) and O449 (N22837, `n = 61`) have
3-rank 1 and pass. Broken certificates are refused.
-/

@[expose] public section

-- one kernel check at a time
set_option Elab.async false

namespace SignedDifferenceSets.Tests.CubeRule

/-- The Paley set of GF(27) = 𝔽₃[x]/(x³ + 2x + 1) (nonzero squares), as bits. -/
def paley27 : ℕ := 0x11be2d2

set_option maxRecDepth 100000 in
theorem paley27_isSDS :
    IsSDS 13 6 (fun x : Grp [3, 3, 3] => ofMasks paley27 0 (Indexed.equiv x)) :=
  isSDS_of_checkSet (G := ZMod 3 × ZMod 3 × ZMod 3) (P := paley27) (N := 0) (by decide +kernel)

/-- The rule on the Paley set of GF(27): `r = 3`, `j = 2`, so `3 · 9 ≤ 27`, with equality. -/
theorem paley27_bound : 3 * 9 ^ (3 - 2) ≤ 3 ^ 3 := by
  by_contra h
  exact paley27_isSDS.cube_rule (φ := AddMonoidHom.id _) Function.surjective_id
    (Grp.nsmul_eq_zero [3, 3, 3] (by decide)) (r := 3) (j := 2) (Grp.card_eq _) (by norm_num)
    (by norm_num) (x := 1) (u := -2) (by decide) (by decide)
    (fun A B h => cubeIn_of_cubeCheck (N := 3) (by decide +kernel) (by norm_num) h)
    (by omega)

example : 3 * 9 ^ (3 - 2) = 3 ^ 3 := by norm_num

set_option linter.style.longLine false in
/-- The Paley set of GF(243) = 𝔽₃[x]/(x⁵ + 2x + 1), as bits. -/
def paley243 : ℕ := 0x1608ab78b33101788dd9b2ae9effd16e585509ec256e798f00f1b930ba6d2

set_option maxRecDepth 100000 in
theorem paley243_isSDS :
    IsSDS 121 60 (fun x : Grp [3, 3, 3, 3, 3] => ofMasks paley243 0 (Indexed.equiv x)) :=
  isSDS_of_checkSet (G := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) (P := paley243) (N := 0)
    (by decide +kernel)

/-- The rule on the Paley set of GF(243): `r = 5`, `j = 3`, so `3 · 81 ≤ 243`, with equality. -/
theorem paley243_bound : 3 * 9 ^ (5 - 3) ≤ 3 ^ 5 := by
  by_contra h
  exact paley243_isSDS.cube_rule (φ := AddMonoidHom.id _) Function.surjective_id
    (Grp.nsmul_eq_zero [3, 3, 3, 3, 3] (by decide)) (r := 5) (j := 3) (Grp.card_eq _)
    (by norm_num) (by norm_num) (x := -179) (u := -20) (by decide) (by decide)
    (fun A B h => cubeIn_of_cubeCheck (N := 9) (by decide +kernel) (by norm_num) h)
    (by omega)

example : 3 * 9 ^ (5 - 3) = 3 ^ 5 := by norm_num

/-! O272 (N9959, C₂₀₁, `n = 37`) and O449 (N22837, C₂₉₁, `n = 61`): the cube data hold, but
the 3-rank is 1 < `j`, so no certificate exists. -/

example : cubeCheck 7 37 (-71) (3 ^ 2 * -28) = true := by decide +kernel

example : cubeCheck 9 61 (-179) (3 ^ 3 * -20) = true := by decide +kernel

example : ¬ CubeCert.Kills ⟨9959, [201], 169, 132⟩ ⟨[3], 1, -71, -28, 2, 7⟩ := by
  decide +kernel

example : ¬ CubeCert.Kills ⟨22837, [291], 241, 180⟩ ⟨[3], 1, -179, -20, 3, 9⟩ := by
  decide +kernel

/-! Broken certificates for N14422 are refused. -/

/-- The genuine one passes. -/
example : CubeCert.Kills ⟨14422, [3, 3, 3, 3, 3], 45, 2⟩
    ⟨[3, 3, 3, 3, 3], 5, 197, -14, 2, 7⟩ := by
  decide +kernel

/-- A wrong `x`: the cube check fails. -/
example : ¬ CubeCert.Kills ⟨14422, [3, 3, 3, 3, 3], 45, 2⟩
    ⟨[3, 3, 3, 3, 3], 5, 196, -14, 2, 7⟩ := by
  decide +kernel

/-- A `u` with a factor 3 (`j` too small) is refused. -/
example : ¬ CubeCert.Kills ⟨14422, [3, 3, 3, 3, 3], 45, 2⟩
    ⟨[3, 3, 3, 3, 3], 5, 197, -42, 1, 7⟩ := by
  decide +kernel

/-- A box too small is refused. -/
example : ¬ CubeCert.Kills ⟨14422, [3, 3, 3, 3, 3], 45, 2⟩
    ⟨[3, 3, 3, 3, 3], 5, 197, -14, 2, 6⟩ := by
  decide +kernel

/-- The row on Z₃³ × Z₉ with a rank-3 quotient only: `27 < 27` fails. -/
example : ¬ CubeCert.Kills ⟨14584, [3, 3, 3, 9], 121, 12⟩
    ⟨[3, 3, 3, 1], 3, -307, -140, 2, 12⟩ := by
  decide +kernel

/-- A wrong row `k` (`n = 49`): the cube check at the wrong `n` fails. -/
example : ¬ CubeCert.Kills ⟨14422, [3, 3, 3, 3, 3], 51, 2⟩
    ⟨[3, 3, 3, 3, 3], 5, 197, -14, 2, 7⟩ := by
  decide +kernel

/-- N14422 in its concrete form. -/
example : ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) 45 2 :=
  CubeRuleRows.n14422_not_hasSDS _

end SignedDifferenceSets.Tests.CubeRule
