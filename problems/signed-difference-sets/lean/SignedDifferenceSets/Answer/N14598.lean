module

public import SignedDifferenceSets.SetCheckSplit

/-!
# N14598: a (243, 121, 40) SDS in C₃ × C₃ × C₃ × C₉

Open in Gordon's table (`SDS(243,121,40,[3,3,3,9])`, 2026-11-05). The set is object O525
(`objects/O525.txt`); this file is generated from it by `solver/answer.py`, its shifts
checked in 6 ranges.
-/

@[expose] public section

namespace SignedDifferenceSets.Answer.N14598

-- A literal cannot span lines.
set_option linter.style.longLine false in
/-- Object O525's plus elements, as bits over the element numbers of `Indexed`. -/
def plus : ℕ := 0x321d9232f2fbb96a28426a32e258a0bfb461e31e5d51b10b1284d8468ca6

set_option linter.style.longLine false in
/-- Object O525's minus elements, as bits over the element numbers of `Indexed`. -/
def minus : ℕ := 0x4804020000104000000800000000000000004000000000000804000004000

/-- Object O525: the sign of each element. -/
def sds : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9 → SignType :=
  fun x => ofMasks plus minus (Indexed.equiv x)

set_option maxRecDepth 100000 in
theorem count :
    countOk (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) 121 plus minus = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 0 to 39. -/
theorem shifts1 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) 40 plus minus) 0 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 40 to 80. -/
theorem shifts2 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) 40 plus minus) 40 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 81 to 120. -/
theorem shifts3 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) 40 plus minus) 81 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 121 to 161. -/
theorem shifts4 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) 40 plus minus) 121 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 162 to 201. -/
theorem shifts5 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) 40 plus minus) 162 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 202 to 242. -/
theorem shifts6 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) 40 plus minus) 202 41 =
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

/-- N14598: C₃ × C₃ × C₃ × C₉ has a signed difference set with
parameters (243, 121, 40). -/
theorem hasSDS :
    HasSDS (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 9) 121 40 :=
  ⟨sds, isSDS⟩

end SignedDifferenceSets.Answer.N14598
