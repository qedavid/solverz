module

public import SignedDifferenceSets.Halving
public import SignedDifferenceSets.KleinJoin

/-!
# Tests for the G2 round-2 rules (halving, the real level on C₂ × C₂ × V)

Controls with known sets pass: O130 (`(80, 50, 14)` on `ZMod 4 × ZMod 20`), O215 (`(160, 40, 4)` on
`ZMod 2 × ZMod 80`) and R80's constructed CW(52, 36) on `ZMod 4 × ZMod 13` leave a halved vector;
O130 and O215 leave a choice in the real-level join. Broken certificates are refused.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.G2b

open CosetSearch KleinJoin

set_option maxRecDepth 100000

/-- Halving control o130: SDS(80,50,14,[4, 20]) exists, so its search finds a vector. -/
def o130Row : Row := ⟨0, [4, 20], 50, 14⟩

def o130Cert : HalvingCert :=
  ⟨⟨2, 2, 34, 25, [5], [[1], [0, 1]],
    [[1], [0, 1]]⟩, 3, 2⟩

example : o130Cert.Ok o130Row := by decide +kernel

example : o130Cert.search o130Row = false := by decide +kernel

/-- A broken certificate (`p = 4`, not prime) is refused. -/
example : ¬ ({ o130Cert with p := 4 } : HalvingCert).Ok o130Row := by decide +kernel

/-- Halving control o215: SDS(160,40,4,[2, 80]) exists, so its search finds a vector. -/
def o215Row : Row := ⟨0, [2, 80], 40, 4⟩

def o215Cert : HalvingCert :=
  ⟨⟨8, 2, 26, 19, [5], [[0, 1], [0, 1]],
    [[0, 65], [0, 16]]⟩, 3, 2⟩

example : o215Cert.Ok o215Row := by decide +kernel

example : o215Cert.search o215Row = false := by decide +kernel

/-- A broken certificate (`p = 4`, not prime) is refused. -/
example : ¬ ({ o215Cert with p := 4 } : HalvingCert).Ok o215Row := by decide +kernel

/-- Halving control cw52: SDS(52,36,0,[4, 13]) exists, so its search finds a vector. -/
def cw52Row : Row := ⟨0, [4, 13], 36, 0⟩

def cw52Cert : HalvingCert :=
  ⟨⟨2, 6, 6, 17, [13], [[1], [0, 1]],
    [[1], [0, 1]]⟩, 3, 2⟩

example : cw52Cert.Ok cw52Row := by decide +kernel

example : cw52Cert.search cw52Row = false := by decide +kernel

/-- A broken certificate (`p = 4`, not prime) is refused. -/
example : ¬ ({ cw52Cert with p := 4 } : HalvingCert).Ok cw52Row := by decide +kernel

/-- Real-level control O215: its lists and the join on them find a choice. -/
example : onGrp [1, 5] (fun v add =>
    cosetListCheck v add 32 40 4 3 26 [[36, 42]]) = true := by
  decide +kernel

example : onGrp [1, 5] (fun v add =>
    cosetListCheck v add 32 36 0 3 6 [[32, 38]]) = true := by
  decide +kernel

example : onGrp [1, 5] (fun v add => kleinJoinV v add 8 [[10, 4, 4, 4, 4]]
    [[6, 0, 0, 0, 0]]) = false := by
  decide +kernel

/-- A list missing its entry is refused. -/
example : onGrp [1, 5] (fun v add =>
    cosetListCheck v add 32 36 0 3 6 []) = false := by
  decide +kernel

/-- Real-level control O130: its lists and the join on them find a choice. -/
example : onGrp [1, 5] (fun v add =>
    cosetListCheck v add 16 50 14 3 34 [[24, 18]]) = true := by
  decide +kernel

example : onGrp [1, 5] (fun v add =>
    cosetListCheck v add 16 36 0 3 6 [[16, 22]]) = true := by
  decide +kernel

example : onGrp [1, 5] (fun v add => kleinJoinV v add 4 [[2, 8, 8, 8, 8]]
    [[6, 0, 0, 0, 0]]) = false := by
  decide +kernel

/-- A list missing its entry is refused. -/
example : onGrp [1, 5] (fun v add =>
    cosetListCheck v add 16 36 0 3 6 []) = false := by
  decide +kernel

end SignedDifferenceSets.Tests.G2b
