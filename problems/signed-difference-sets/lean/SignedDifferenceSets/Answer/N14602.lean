module

public import SignedDifferenceSets.SetCheckSplit

/-!
# N14602: a (243, 121, 40) SDS in C₉ × C₂₇

Open in Gordon's table (`SDS(243,121,40,[9,27])`, 2026-11-05). The set is object O527
(`objects/O527.txt`); this file is generated from it by `solver/answer.py`, its shifts
checked in 6 ranges.
-/

@[expose] public section

namespace SignedDifferenceSets.Answer.N14602

-- A literal cannot span lines.
set_option linter.style.longLine false in
/-- Object O527's plus elements, as bits over the element numbers of `Indexed`. -/
def plus : ℕ := 0x577e413e8ad57a462cca1a3169bb8384e09b01409312d66c7c788e12eca1

set_option linter.style.longLine false in
/-- Object O527's minus elements, as bits over the element numbers of `Indexed`. -/
def minus : ℕ := 0x4001008800000000000000000020900800800000000020020000000

/-- Object O527: the sign of each element. -/
def sds : ZMod 9 × ZMod 27 → SignType :=
  fun x => ofMasks plus minus (Indexed.equiv x)

set_option maxRecDepth 100000 in
theorem count :
    countOk (ZMod 9 × ZMod 27) 121 plus minus = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 0 to 39. -/
theorem shifts1 :
    allFrom (shiftOk (ZMod 9 × ZMod 27) 40 plus minus) 0 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 40 to 80. -/
theorem shifts2 :
    allFrom (shiftOk (ZMod 9 × ZMod 27) 40 plus minus) 40 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 81 to 120. -/
theorem shifts3 :
    allFrom (shiftOk (ZMod 9 × ZMod 27) 40 plus minus) 81 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 121 to 161. -/
theorem shifts4 :
    allFrom (shiftOk (ZMod 9 × ZMod 27) 40 plus minus) 121 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 162 to 201. -/
theorem shifts5 :
    allFrom (shiftOk (ZMod 9 × ZMod 27) 40 plus minus) 162 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 202 to 242. -/
theorem shifts6 :
    allFrom (shiftOk (ZMod 9 × ZMod 27) 40 plus minus) 202 41 =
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

/-- N14602: C₉ × C₂₇ has a signed difference set with
parameters (243, 121, 40). -/
theorem hasSDS :
    HasSDS (ZMod 9 × ZMod 27) 121 40 :=
  ⟨sds, isSDS⟩

end SignedDifferenceSets.Answer.N14602
