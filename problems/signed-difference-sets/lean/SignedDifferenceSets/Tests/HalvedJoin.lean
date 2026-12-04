module

public import SignedDifferenceSets.HalvedJoinRows.Part01
public import SignedDifferenceSets.HalvedQuadRows.Part01

/-!
# Tests for the halved join (`HalvedJoin`, `HalvedQuad`)

Control: O215 = N5885 (160, 40, 4) on `Z2 × Z80` has an SDS; its certificate holds and both lists
pass (8 halved contractions, 4 halved twists), but the join finds compatible pairs, so the rule
does not kill it. Broken certificates are refused: a list missing an entry, a wrong `m`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.HalvedJoinTests

open Halving HalvedJoin CosetSearch HalvedJoinRows HalvedQuadRows

set_option Elab.async false

/-- N5885 = O215 (an SDS exists) SDS(160,40,4,[2, 80]): `L = ZMod 8 × Grp [5]`,
`c = 2`, `x ↦ 3x`, `m = 3`; 8 halved contractions, 4 halved twists. -/
def n5885Row : Row := ⟨5885, [2, 80], 40, 4⟩

/-- N5885's certificate. -/
def n5885Cert : HalfPairCert :=
  ⟨⟨⟨8, 2, 26, 19, [5], [[0, 1], [0, 1]],
    [[0, 65], [0, 16]]⟩, 3, 2⟩, [1, 0], [1, 0], 3, 19⟩

theorem n5885_ok : n5885Cert.Ok n5885Row := by decide +kernel

/-- N5885's `p`-fixed halved contractions. -/
def n5885L1 : List (List ℕ) :=
  [[2, 2, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 2], [2, 2, 2, 2, 3, 2, 3, 2, 3, 2, 3, 2, 3], [2, 2, 2, 3, 2,
    2, 2, 3, 3, 2, 3, 2, 3], [2, 2, 2, 3, 2, 2, 3, 2, 3, 2, 3, 3, 2], [2, 2, 3, 2, 3, 2, 2, 2, 3, 2,
    3, 3, 2], [2, 2, 3, 3, 2, 2, 2, 2, 3, 2, 3, 2, 3], [2, 3, 2, 2, 3, 2, 2, 2, 3, 2, 3, 2, 3], [2,
    3, 2, 3, 2, 2, 2, 2, 3, 2, 3, 3, 2]]

/-- N5885's `p`-fixed halved twists. -/
def n5885L2 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 3, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 3, 4, 3], [2, 2, 2, 2, 2,
    2, 2, 2, 3, 2, 1, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 1, 4, 3]]

set_option maxRecDepth 100000 in
theorem n5885_l1 : n5885Cert.list₁ n5885Row n5885L1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem n5885_l2 : n5885Cert.list₂ 2 n5885L2 = true := by decide +kernel

def n5885VL1 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1,
    0, 0, 1, 1, 1, 0, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
    1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1], [1, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0,
    1, 1, 0], [1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0,
    1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 0, 1,
    0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], [1,
    0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1,
    1, 0, 1, 0, 0, 0, 0]]

def n5885VL2 : List (List ℤ) :=
  [[1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 0], [2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [2, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -1, 0, 0, 0, 0]]

theorem n5885_v1 : n5885Cert.vecs 2 n5885L1 n5885VL1 = true := by
  decide +kernel

theorem n5885_v2 : n5885Cert.vecs 2 n5885L2 n5885VL2 = true := by
  decide +kernel

/-- O215's join is not empty: the rule leaves the row alive. -/
theorem n5885_join_alive : n5885Cert.join 2 n5885VL1 n5885VL2 = false := by
  decide +kernel

/-- A list missing an entry is refused. -/
example : n5885Cert.list₁ n5885Row n5885L1.tail = false := by decide +kernel

example : n730Cert.list₂ 2 n730L2.tail = false := by decide +kernel

example : n3605Cert.list₂ 4 n3605L2.tail = false := by decide +kernel

/-- Vectors that do not match the list are refused. -/
example : n730Cert.vecs 2 n730L1 n730VL1.tail = false := by decide +kernel

/-- A wrong `m` is refused. -/
example : ¬ ({ n5885Cert with m := 5 } : HalfPairCert).Ok n5885Row := by decide +kernel

example : ¬ ({ n3605Cert with m := 5 } : HalfQuadCert).Ok n3605Row := by decide +kernel

end SignedDifferenceSets.Tests.HalvedJoinTests
