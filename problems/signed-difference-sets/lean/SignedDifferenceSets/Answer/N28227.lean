module

public import SignedDifferenceSets.SetCheckSplit

/-!
# N28227: a (324, 137, 56) SDS in C₃ × C₃ × C₆ × C₆

Open in Gordon's table (`SDS(324,137,56,[3,3,6,6])`, 2026-11-05). The set is object O529
(`objects/O529.txt`); this file is generated from it by `solver/answer.py`, its shifts
checked in 8 ranges. The set is P − [0] for Kovaľ's (324, 136, 58, 56) partial difference set P
(Zenodo 10.5281/zenodo.23210829, Construction 5.4), an SDS by `IsPDS.hasSDS` (C11), moved to
C₃ × C₃ × C₆ × C₆ by CRT; checked here directly.
-/

@[expose] public section

namespace SignedDifferenceSets.Answer.N28227

-- A literal cannot span lines.
set_option linter.style.longLine false in
/-- Object O529's plus elements, as bits over the element numbers of `Indexed`. -/
def plus : ℕ := 0x6cffe4c09a8152304fb8ab030c8063501ab9192ff9b498616a8e88b241e5023013c526a314a528454

set_option linter.style.longLine false in
/-- Object O529's minus elements, as bits over the element numbers of `Indexed`. -/
def minus : ℕ := 0x1

/-- Object O529: the sign of each element. -/
def sds : ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6 → SignType :=
  fun x => ofMasks plus minus (Indexed.equiv x)

set_option maxRecDepth 100000 in
theorem count :
    countOk (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 137 plus minus = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 0 to 39. -/
theorem shifts1 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 56 plus minus) 0 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 40 to 80. -/
theorem shifts2 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 56 plus minus) 40 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 81 to 120. -/
theorem shifts3 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 56 plus minus) 81 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 121 to 161. -/
theorem shifts4 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 56 plus minus) 121 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 162 to 201. -/
theorem shifts5 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 56 plus minus) 162 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 202 to 242. -/
theorem shifts6 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 56 plus minus) 202 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 243 to 282. -/
theorem shifts7 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 56 plus minus) 243 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 283 to 323. -/
theorem shifts8 :
    allFrom (shiftOk (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 56 plus minus) 283 41 =
      true := by
  decide +kernel

theorem isSDS : IsSDS 137 56 sds := by
  have h := shifts1
  have h := allFrom_append h shifts2
  have h := allFrom_append h shifts3
  have h := allFrom_append h shifts4
  have h := allFrom_append h shifts5
  have h := allFrom_append h shifts6
  have h := allFrom_append h shifts7
  have h := allFrom_append h shifts8
  exact isSDS_of_checkSplit count h

/-- N28227: C₃ × C₃ × C₆ × C₆ has a signed difference set with
parameters (324, 137, 56). -/
theorem hasSDS :
    HasSDS (ZMod 3 × ZMod 3 × ZMod 6 × ZMod 6) 137 56 :=
  ⟨sds, isSDS⟩

end SignedDifferenceSets.Answer.N28227
