module

public import SignedDifferenceSets.RuleERows.Part01

/-!
# Tests for Rule E (R87)

Controls with known sets pass: on O126's group `ZMod 8 × ZMod 8` with `(64, 46, 10)`
(`V = ZMod 1`), O418's `(256, 174, 74)` and O405/O406's `(256, 154, 54)` on `|U| = 256`, the
map and self-conjugacy parts hold and the box test finds the rigid form (`boxCheck = false`), so
Rule E does not kill them. O130 (`(80, 50, 14)` on `ZMod 4 × ZMod 20`) and O215 (`(160, 40, 4)` on
`ZMod 2 × ZMod 80`) have no map onto `ZMod 4 × ZMod 8`: a certificate is refused. Broken
certificates (a wrong `s`, a wrong `m`, a non-surjective map) are refused.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.RuleE

open SignedDifferenceSets.RuleERows

/-- O126's row: `SDS(64, 46, 10)` on `ZMod 8 × ZMod 8` exists. -/
def o126Row : Row := ⟨0, [8, 8], 46, 10⟩

/-- Rule E's data for O126 (`V = ZMod 1`, `m = 3`, `s = 26`). -/
def o126Cert : RuleECert := ⟨1, 3, 1, 1, 26, [1], [[1], [0, 1], [0, 0]], [[1], [0, 1], [0]]⟩

/-- The map onto `ZMod 4 × ZMod 8 × ZMod 1` is fine. -/
example : MapOk o126Row.ms (4 :: 8 :: o126Cert.ks) o126Cert.A ∧
    SurjCert o126Row.ms (4 :: 8 :: o126Cert.ks) o126Cert.A o126Cert.P := by decide +kernel

/-- The rigid form `Z = 4 − 3 [h]` fits the box: no kill. -/
example : RuleE.boxCheck 4 (8 * o126Cert.c o126Row) 3 13 = false := by decide +kernel

example : ¬ o126Cert.Ok o126Row := by decide +kernel

/-- O418's parameters `(256, 174, 74)`, `|U| = 256`: `Z = 16 + 5 [h]` fits (`s/2 = 69`). -/
example : RuleE.boxCheck 4 64 5 69 = false := by decide

/-- O405/O406's parameters `(256, 154, 54)`: `Z = 16 − 5 [h]` fits (`s/2 = 59`). -/
example : RuleE.boxCheck 4 64 5 59 = false := by decide

/-- O130's group has no map onto `ZMod 8`: N5886's certificate shape is refused there. -/
example : ¬ n5886Cert.Ok ⟨0, [4, 20], 50, 14⟩ := by decide +kernel

/-- O215's group `ZMod 2 × ZMod 80`: no form onto `ZMod 4` from the first factor. -/
example : ¬ n5886Cert.Ok ⟨5885, [2, 80], 40, 4⟩ := by decide +kernel

/-- A wrong sign sum is refused. -/
example : ¬ ({ n5886Cert with s := 28 } : RuleECert).Ok n5886Row := by decide +kernel

/-- A wrong `m` is refused. -/
example : ¬ ({ n5886Cert with p := 5 } : RuleECert).Ok n5886Row := by decide +kernel

/-- A map that is not onto (both forms from one factor) is refused. -/
example : ¬ ({ n5886Cert with A := [[0, 1], [0, 1], [0, 1]] } : RuleECert).Ok n5886Row := by
  decide +kernel

end SignedDifferenceSets.Tests.RuleE
