module

public import SignedDifferenceSets.SetCheckSplit

/-!
# N14599: a (243, 121, 40) SDS in C₃ × C₃ × C₂₇

Open in Gordon's table (`SDS(243,121,40,[3,3,27])`, 2026-11-05). The set is object O528
(`objects/O528.txt`); this file is generated from it by `solver/answer.py`, its shifts
checked in 6 ranges.
-/

@[expose] public section

namespace SignedDifferenceSets.Answer.N14599

-- A literal cannot span lines.
set_option linter.style.longLine false in
/-- Object O528's plus elements, as bits over the element numbers of `Indexed`. -/
def plus : ℕ := 0x1a83557ad12c6e18fcb106090c260d966e68ca1b8ab2173ab29076b23e01d

set_option linter.style.longLine false in
/-- Object O528's minus elements, as bits over the element numbers of `Indexed`. -/
def minus : ℕ := 0x8000a000000000001200208400001000000000080000001000000000

/-- Object O528: the sign of each element. -/
def sds : ZMod 3 × ZMod 3 × ZMod 27 → SignType :=
  fun x => ofMasks plus minus (Indexed.equiv x)

set_option maxRecDepth 100000 in
theorem count :
    countOk (ZMod 3 × ZMod 3 × ZMod 27) 121 plus minus = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 0 to 39. -/
theorem shifts1 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 27) 40 plus minus) 0 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 40 to 80. -/
theorem shifts2 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 27) 40 plus minus) 40 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 81 to 120. -/
theorem shifts3 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 27) 40 plus minus) 81 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 121 to 161. -/
theorem shifts4 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 27) 40 plus minus) 121 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 162 to 201. -/
theorem shifts5 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 27) 40 plus minus) 162 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 202 to 242. -/
theorem shifts6 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 27) 40 plus minus) 202 41 =
      true := by
  decide +kernel

theorem isSDS : IsSDS 121 40 sds := by
  have h := shifts1
  have h := allFrom_append h shifts2
  have h := allFrom_append h shifts3
  have h := allFrom_append h shifts4
  have h := allFrom_append h shifts5
  have h := allFrom_append h shifts6
  exact isSDS_of_checkSplit count h

/-- N14599: C₃ × C₃ × C₂₇ has a signed difference set with
parameters (243, 121, 40). -/
theorem hasSDS :
    HasSDS (ZMod 3 × ZMod 3 × ZMod 27) 121 40 :=
  ⟨sds, isSDS⟩

end SignedDifferenceSets.Answer.N14599
