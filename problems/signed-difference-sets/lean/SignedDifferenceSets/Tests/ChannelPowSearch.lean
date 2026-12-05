module

public import SignedDifferenceSets.ChannelPowSearch

/-!
# Tests for `ChannelPowSearch`

Stored sets with `p = 2`: `O130` (`C4 × C20`), `O215` (`C2 × C80`) and R80's CW(52, 36) on
`Z4 × Z13`. Each meets the row bookkeeping (`ChanRow`: map, Kronecker units, cover) and its
channel difference lies in a certified class whose search fails, so it is not killed (O215's
search is left out: it exceeds the kernel's memory). Broken inputs are refused: a class dropped
from the cover, a unit outside the Kronecker group, a flipped sign in the orbit forest. Generated
by `solver/chanpowrows.py --tests`, then edited: CW52's surjectivity certificate is `[1, 1]`
(`13 + 40 ≡ 1 mod 52`), not `[1, 10]`.
-/

@[expose] public section

namespace SignedDifferenceSets.ChannelPowSearch.Tests

set_option maxRecDepth 100000

/-- `O130` on `ZMod 20`: the class holding its `Δ` (translate 0). -/
def o130_c0 : Cert where
  b₁ := 0
  n₁ := false
  b₂ := 0
  n₂ := false
  reps := [1, 2, 0, 5]
  lab := [2, 0, 1, 0, 1, 3, 1, 0, 1, 0, 2, 0, 1, 0, 1, 3, 1, 0, 1, 0]
  dep := [0, 0, 0, 1, 4, 0, 1, 3, 3, 2, 1, 1, 1, 2, 3, 1, 2, 4, 2, 3]
  par := [0, 0, 0, 1, 14, 0, 2, 9, 18, 3, 0, 1, 2, 3, 18, 5, 6, 7, 6, 9]
  gi := [0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 2]
  gs := [2]
  neg := [false, false, false, false, true, false, false, false, true, false, true, true, true,
    true, false, false, true, true, false, true]
  zw := [(3, 5, 2)]
  k := 1

example : OrbOK 20 (gensOf 3 1 10 true o130_c0) o130_c0.reps o130_c0.lab o130_c0.neg
    o130_c0.dep o130_c0.par o130_c0.gi o130_c0.zw := by decide +kernel

/-- `O130` is not killed: its class search fails. -/
example : searchD 20 (2 * 4) (((50 : ℕ) : ℤ) - 14).toNat 10 o130_c0.reps o130_c0.lab
    o130_c0.neg o130_c0.zw o130_c0.gs 1 0 = false := by decide +kernel

/-- `O130`, class 1. -/
def o130_c1 : Cert where
  b₁ := 1
  n₁ := false
  b₂ := 0
  n₂ := false
  reps := [0, 5, 2]
  lab := [0, 0, 2, 0, 0, 1, 1, 2, 1, 1, 0, 0, 2, 0, 0, 1, 1, 2, 1, 1]
  dep := [0, 1, 0, 4, 2, 0, 2, 1, 3, 2, 1, 2, 1, 3, 3, 1, 1, 2, 4, 3]
  par := [0, 0, 0, 13, 1, 0, 16, 2, 9, 16, 0, 1, 2, 4, 4, 5, 5, 7, 8, 9]
  gi := [0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2]
  gs := [2]
  neg := [false, false, false, true, false, false, true, false, false, false, true, true, true,
    false, true, true, false, true, true, true]
  zw := []
  k := 1

/-- `O130` meets the row bookkeeping; only the search fails. -/
example : ChanRow [4, 20] [0, 1] [0, 1] 20 4 50 14 2 1 5 10 3 4 1 1 7
    [(0, false), (1, false)] [o130_c0, o130_c1] := by
  decide +kernel

/-- A class dropped: the cover fails. -/
example : ¬ ChanRow [4, 20] [0, 1] [0, 1] 20 4 50 14 2 1 5 10 3 4 1 1 7
    [(0, false), (1, false)] [o130_c1] := by
  decide +kernel

/-- A unit outside the Kronecker group (11) is refused. -/
example : ¬ ChanRow [4, 20] [0, 1] [0, 1] 20 4 50 14 2 1 5 10 11 4 1 1 7
    [(0, false), (1, false)] [o130_c0, o130_c1] := by
  decide +kernel

/-- One sign of the forest flipped: refused. -/
example : ¬ OrbOK 20 (gensOf 3 1 10 true o130_c0) o130_c0.reps o130_c0.lab
    [false, false, false, true, true, false, false, false, true, false, true, true, true, true,
      false, false, true, true, false, true]
    o130_c0.dep o130_c0.par o130_c0.gi o130_c0.zw := by decide +kernel

/-- `O215` on `ZMod 80`: the class holding its `Δ` (translate 30). -/
def o215_c0 : Cert where
  b₁ := 0
  n₁ := false
  b₂ := 0
  n₂ := false
  reps := [1, 2, 4, 7, 8, 11, 13, 22, 10, 0, 5, 25, 20]
  lab := [9, 0, 1, 0, 2, 10, 1, 3, 4, 0, 8, 5, 2, 6, 1, 10, 4, 5, 1, 5, 12, 3, 7, 3, 4, 11, 7, 0, 2,
    3, 8, 6, 4, 5, 7, 11, 2, 6, 7, 6, 9, 0, 1, 0, 2, 10, 1, 3, 4, 0, 8, 5, 2, 6, 1, 10, 4, 5, 1, 5,
    12, 3, 7, 3, 4, 11, 7, 0, 2, 3, 8, 6, 4, 5, 7, 11, 2, 6, 7, 6]
  dep := [0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 0, 1, 0, 4, 1, 4, 4, 2, 2, 0, 1, 0, 3, 1, 0, 2, 3, 3, 3,
    1, 3, 3, 1, 3, 2, 2, 2, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2, 1, 3, 2, 3, 3, 3, 3, 1, 2,
    1, 2, 2, 1, 1, 4, 4, 4, 2, 4, 2, 2, 4, 1, 3, 3, 3, 2]
  par := [0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 54, 5, 56, 57, 6, 33, 0, 7, 0, 63, 8, 0, 66, 9,
    36, 63, 10, 37, 72, 11, 38, 75, 12, 39, 66, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
    18, 15, 72, 19, 18, 19, 20, 21, 22, 21, 24, 25, 22, 27, 28, 29, 30, 31, 24, 33, 34, 25, 36, 37,
    38, 39]
  gi := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0,
    0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 0, 0, 2, 2, 0, 2,
    2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2]
  gs := [2, 8, 1]
  neg := [false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, true, false, true, true, false, false, false, false, false, true, false, false, true,
    false, false, false, false, false, true, false, false, true, false, false, false, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, false, true,
    false, false, true, true, false, true, true, false, true, true, false, true, true, true, true,
    true, false, true, true, false, true, true, true, true]
  zw := [(10, 15, 0), (11, 75, 0), (12, 20, 2)]
  k := 11

example : OrbOK 80 (gensOf 3 1 40 true o215_c0) o215_c0.reps o215_c0.lab o215_c0.neg
    o215_c0.dep o215_c0.par o215_c0.gi o215_c0.zw := by decide +kernel

/-- `O215` meets the row bookkeeping; only the search fails. -/
example : ChanRow [2, 80] [0, 1] [0, 1] 80 2 40 4 2 3 5 40 3 4 1 1 27
    [(0, false)] [o215_c0] := by
  decide +kernel

/-- A unit outside the Kronecker group (7) is refused. -/
example : ¬ ChanRow [2, 80] [0, 1] [0, 1] 80 2 40 4 2 3 5 40 7 4 1 1 27
    [(0, false)] [o215_c0] := by
  decide +kernel

/-- `CW52` on `ZMod 52`: the class holding its `Δ` (translate 8). -/
def cw52_c0 : Cert where
  b₁ := 0
  n₁ := false
  b₂ := 0
  n₂ := false
  reps := [2, 4, 8, 14, 0, 1, 5, 7, 17, 13]
  lab := [4, 5, 0, 5, 1, 6, 0, 7, 2, 5, 1, 7, 1, 9, 3, 6, 3, 8, 0, 6, 2, 7, 3, 8, 2, 8, 4, 5, 0, 5,
    1, 6, 0, 7, 2, 5, 1, 7, 1, 9, 3, 6, 3, 8, 0, 6, 2, 7, 3, 8, 2, 8]
  dep := [0, 0, 0, 1, 0, 0, 1, 0, 0, 2, 3, 2, 1, 0, 0, 1, 2, 0, 2, 3, 2, 1, 2, 3, 1, 2, 1, 1, 1, 2,
    1, 1, 2, 1, 1, 3, 2, 3, 2, 1, 1, 2, 1, 1, 3, 2, 3, 2, 3, 2, 2, 1]
  par := [0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 36, 21, 4, 0, 0, 5, 42, 0, 6, 45, 24, 7, 42, 49, 8, 51, 0,
    1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 11, 12, 13, 14, 15, 14, 17, 18, 15, 20, 21, 22, 51, 24, 17]
  gi := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0]
  gs := [2]
  neg := [false, false, false, false, false, false, false, false, false, false, true, false, false,
    false, false, false, true, false, false, true, false, false, false, true, false, true, true,
    true, true, true, true, true, true, true, true, true, false, true, true, false, true, true,
    false, true, true, false, true, true, true, false, true, false]
  zw := [(5, 9, 0), (6, 45, 0), (7, 11, 0), (8, 49, 0), (9, 13, 2)]
  k := 1

example : OrbOK 52 (gensOf 3 1 26 true cw52_c0) cw52_c0.reps cw52_c0.lab cw52_c0.neg
    cw52_c0.dep cw52_c0.par cw52_c0.gi cw52_c0.zw := by decide +kernel

/-- `CW52` is not killed: its class search fails. -/
example : searchD 52 (2 * 1) (((36 : ℕ) : ℤ) - 0).toNat 26 cw52_c0.reps cw52_c0.lab
    cw52_c0.neg cw52_c0.zw cw52_c0.gs 1 0 = false := by decide +kernel

/-- `CW52`, class 1. -/
def cw52_c1 : Cert where
  b₁ := 1
  n₁ := false
  b₂ := 0
  n₂ := false
  reps := [0, 2, 3, 8, 6]
  lab := [0, 0, 1, 2, 0, 2, 4, 1, 3, 1, 2, 3, 3, 0, 0, 1, 2, 0, 2, 4, 1, 3, 1, 2, 3, 3, 0, 0, 1, 2,
    0, 2, 4, 1, 3, 1, 2, 3, 3, 0, 0, 1, 2, 0, 2, 4, 1, 3, 1, 2, 3, 3]
  dep := [0, 1, 0, 0, 2, 3, 0, 1, 0, 6, 1, 6, 4, 3, 5, 3, 4, 5, 5, 1, 5, 3, 2, 4, 2, 1, 1, 2, 1, 1,
    3, 2, 1, 2, 1, 5, 2, 5, 5, 4, 4, 4, 3, 6, 6, 2, 4, 4, 3, 5, 3, 2]
  par := [0, 0, 0, 0, 1, 31, 0, 2, 0, 35, 3, 37, 21, 4, 40, 22, 42, 40, 23, 6, 46, 24, 7, 42, 25, 8,
    0, 1, 2, 3, 4, 10, 6, 7, 8, 46, 10, 12, 12, 13, 13, 15, 31, 17, 18, 19, 15, 21, 22, 23, 24, 25]
  gi := [0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2,
    2, 0, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2]
  gs := [2, 4]
  neg := [false, false, false, false, false, true, false, false, false, true, false, true, false,
    false, true, false, true, false, false, false, true, false, false, false, false, false, true,
    true, true, true, true, false, true, true, true, false, true, false, true, true, false, true,
    false, true, true, true, false, true, true, true, true, true]
  zw := []
  k := 1

/-- `CW52` meets the row bookkeeping; only the search fails. -/
example : ChanRow [4, 13] [13, 40] [1, 1] 52 1 36 0 2 1 13 26 3 6 1 1 35
    [(0, false), (1, false)] [cw52_c0, cw52_c1] := by
  decide +kernel

/-- A class dropped: the cover fails. -/
example : ¬ ChanRow [4, 13] [13, 40] [1, 1] 52 1 36 0 2 1 13 26 3 6 1 1 35
    [(0, false), (1, false)] [cw52_c1] := by
  decide +kernel

/-- A unit outside the Kronecker group (5) is refused. -/
example : ¬ ChanRow [4, 13] [13, 40] [1, 1] 52 1 36 0 2 1 13 26 5 6 1 1 35
    [(0, false), (1, false)] [cw52_c0, cw52_c1] := by
  decide +kernel

end SignedDifferenceSets.ChannelPowSearch.Tests
