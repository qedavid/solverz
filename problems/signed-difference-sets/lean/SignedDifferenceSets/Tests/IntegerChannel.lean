module

public import SignedDifferenceSets.IntegerChannelRows.Part01
public import SignedDifferenceSets.SetRows.Big.Part58

/-!
# Tests of integer channels (`IntegerChannel`, `IntegerChannelRows`)

Kills as the rows state them. Control: the known set of N19854 on `ZMod 273 = ZMod 3 × ZMod 91`
(B2's class, `n = 81` a square, R78 Finding 4) is fixed by the inertia element `t = 92`
(`t ≡ 1 mod 91`, a primitive root mod 3): the structure `fixed_of_rel` derives and
`mul_le_of_fixed` counts. The certificate checks pass at `n = 9` on `ZMod 21` and only the bound
refuses it. Broken certificates the row predicate refuses: a sign class dropped, `t` not a
primitive root mod `p`, a wrong level count. Dropping the class `77` of order `4` on `ZMod 308`
lets the twist's sign pattern (levels 2, 4, 7 flipped) through the sign check: the `ℤ[i]` step of
`sign_pos` is needed.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.IntegerChannel

open SignedDifferenceSets.IntegerChannel

example : ¬ HasSDS (ZMod 231) 154 33 := IntegerChannelRows.n13219_not_hasSDS
example : ¬ HasSDS (ZMod 308) 187 66 := IntegerChannelRows.n25494_not_hasSDS
example : ¬ HasSDS (ZMod 308) 209 88 := IntegerChannelRows.n25504_not_hasSDS

/-- Control: the set of N19854 is fixed by `t = 92` (B2 with `ε = +1`, no translate needed). -/
theorem n19854_fixed : ∀ x : ZMod 273, SetRows.N19854.sds (92 * x) = SetRows.N19854.sds x := by
  decide +kernel

/-- The certificate checks pass at `n = 9` on `ZMod 21` (`p = 3`, `w = 7`, `n / p = 3`); only the
bound `4 w < n` refuses. -/
theorem cert_n9 : ChannelCert 21 9 0 9 3 7 8 7 1 [(3, 1, 0)] [(1, 12, 6), (7, 2, 1)] [0] := by
  decide +kernel

theorem row_n9 : ¬ ChannelRow 21 9 0 9 3 7 8 7 1 [(3, 1, 0)] [(1, 12, 6), (7, 2, 1)] [0] := by
  decide +kernel

/-- Broken: no sign class (`Vs = []`): all four levels may flip. -/
theorem broken_vs : ¬ ChannelRow 231 154 33 121 11 21 85 210 3 [(11, 1, 0)]
    [(1, 120, 12), (3, 60, 6), (7, 20, 2), (21, 10, 1)] [] := by
  decide +kernel

/-- Broken: `t = 64` is `1 mod 21` but has order `5` mod `11`. -/
theorem broken_t : ¬ ChannelRow 231 154 33 121 11 21 64 210 3 [(11, 1, 0)]
    [(1, 120, 12), (3, 60, 6), (7, 20, 2), (21, 10, 1)] [0] := by
  decide +kernel

/-- Broken: a wrong level count. -/
theorem broken_l : ¬ ChannelRow 231 154 33 121 11 21 85 210 3 [(11, 1, 0)]
    [(1, 120, 12), (3, 60, 6), (7, 20, 3), (21, 10, 1)] [0] := by
  decide +kernel

/-- Broken: without the class `77` (level `7`, characters of order `4` on `V`) the twist's sign
pattern passes the sign check. -/
theorem broken_twist : ¬ ChannelRow 308 187 66 121 11 28 29 56 1 [(11, 1, 0)]
    [(1, 120, 12), (2, 60, 6), (4, 60, 6), (7, 20, 2), (14, 10, 1), (28, 10, 1)]
    [0, 154] := by
  decide +kernel

end SignedDifferenceSets.Tests.IntegerChannel
