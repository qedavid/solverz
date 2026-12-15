module

public import SignedDifferenceSets.CosetOwnershipRows.Part00

/-!
# Tests for coset ownership (`CosetOwnership.lean`)

Control: O235 lives on the triple `(5; Z_7; 4)` (`n = 4 · 5²` on `[5, 35]`), whose channel is a
signed `CW(7, 4)` of units on the `(7, 4, 2)` difference set `{0, 3, 5, 6}`: there the support
certificate must fail, and it does (no difference of `{0, 3, 5, 6}` is met once, and a sign
pattern with all sums `0` mod `5` exists). At `p = 7` the `α²` entries (line sums
`7, 7, 7, −7, 0, 0, 0`) pass the gap test, so `localB … qAll` fails there and rule B is not
claimed; `localB … qBoth` holds. Refusals: a list of `W` with a repeat is not `Nodup`; a support
certificate for `n' = 5` on `ZMod 5` fails (a 4-set of `ZMod 5` meets no difference once and is
no longer excused by `|S| = n'`); a local check whose conclusion is `false` is refused.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.CosetOwnershipTests

open CosetOwnership CosetOwnershipRows.Part00

/-- O235's triple: the support certificate fails on `ZMod 7` at `p = 5`, `n' = 4`. -/
theorem o235_support_fails : supportB 5 4 (els 7) = false := by decide +kernel

/-- The `(7, 4, 2)` difference set: no difference met once. -/
theorem o235_once_fails : onceB (els 7) [0, 3, 5, 6] = false := by decide +kernel

/-- … and a sign pattern with every `Σ s(w) s(w + g) ≡ 0 (mod 5)`. -/
theorem o235_signs_fail : signsB 5 (els 7) [0, 3, 5, 6] = false := by decide +kernel

/-- At `p = 7` not every channel coset has all line sums `±7`. -/
theorem p7_all_fails : localB 7 6 4 qAll = false := by decide +kernel

/-- The `α²` line sums `0, 7, 7, −7, 0, 0, 7` (divided by `7`) pass the gaps. -/
theorem alpha_sq_gaps : (List.range 7).all (fun t => t == 0 ||
    lcorr 7 [0, 1, 1, -1, 0, 0, 1] 0 - lcorr 7 [0, 1, 1, -1, 0, 0, 1] t == 4) = true := by
  decide +kernel

/-- A list of `ZMod 5` with a repeat is refused. -/
theorem repeat_refused : ¬ (els 5 ++ [0]).Nodup := by decide +kernel

/-- `n' = 5` on `ZMod 5` is refused. -/
theorem n5_refused : supportB 7 5 (els 5) = false := by decide +kernel

/-- A local check whose conclusion never holds is refused. -/
theorem false_local_refused : localB 5 4 4 (fun _ => false) = false := by decide +kernel

/-- The rows' certificates (decided in `CosetOwnershipRows.Part00`). -/
theorem certs : SupportCert 7 4 (ZMod 5) ∧ SupportCert 5 4 (ZMod 17) ∧
    LocalOk 7 4 (BothSigns 7) ∧ LocalOk 5 4 (AllSigns 5) :=
  ⟨support7, support5, local7, local5⟩

end SignedDifferenceSets.Tests.CosetOwnershipTests
