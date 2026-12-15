module

public import SignedDifferenceSets.SetCheckSplit

/-!
# N14600: a (243, 121, 40) SDS in C₃ × C₉ × C₉

Open in Gordon's table (`SDS(243,121,40,[3,9,9])`, 2026-11-05). The set is object O526
(`objects/O526.txt`); this file is generated from it by `solver/answer.py`, its shifts
checked in 6 ranges.
-/

@[expose] public section

namespace SignedDifferenceSets.Answer.N14600

-- A literal cannot span lines.
set_option linter.style.longLine false in
/-- Object O526's plus elements, as bits over the element numbers of `Indexed`. -/
def plus : ℕ := 0x1e1a5cea8324041cd65e9708d9185ea2e4e11aa385ded8a19b963013ed221

set_option linter.style.longLine false in
/-- Object O526's minus elements, as bits over the element numbers of `Indexed`. -/
def minus : ℕ := 0x402000000b2200088000000000000000000000000120000000000000000

/-- Object O526: the sign of each element. -/
def sds : ZMod 3 × ZMod 9 × ZMod 9 → SignType :=
  fun x => ofMasks plus minus (Indexed.equiv x)

set_option maxRecDepth 100000 in
theorem count :
    countOk (ZMod 3 × ZMod 9 × ZMod 9) 121 plus minus = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 0 to 39. -/
theorem shifts1 :
    allFrom (shiftOk (ZMod 3 × ZMod 9 × ZMod 9) 40 plus minus) 0 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 40 to 80. -/
theorem shifts2 :
    allFrom (shiftOk (ZMod 3 × ZMod 9 × ZMod 9) 40 plus minus) 40 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 81 to 120. -/
theorem shifts3 :
    allFrom (shiftOk (ZMod 3 × ZMod 9 × ZMod 9) 40 plus minus) 81 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 121 to 161. -/
theorem shifts4 :
    allFrom (shiftOk (ZMod 3 × ZMod 9 × ZMod 9) 40 plus minus) 121 41 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 162 to 201. -/
theorem shifts5 :
    allFrom (shiftOk (ZMod 3 × ZMod 9 × ZMod 9) 40 plus minus) 162 40 =
      true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Shifts 202 to 242. -/
theorem shifts6 :
    allFrom (shiftOk (ZMod 3 × ZMod 9 × ZMod 9) 40 plus minus) 202 41 =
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

/-- N14600: C₃ × C₉ × C₉ has a signed difference set with
parameters (243, 121, 40). -/
theorem hasSDS :
    HasSDS (ZMod 3 × ZMod 9 × ZMod 9) 121 40 :=
  ⟨sds, isSDS⟩

end SignedDifferenceSets.Answer.N14600
