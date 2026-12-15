module

public import SignedDifferenceSets.MaTower

/-!
# Tests for the Ma tower (`MaTower.lean`)

The checks on small inputs: N61805's root (`ZMod 1 × ZMod 13`, fibres `36`, `s = 88`, values
congruent mod `16`) uses `±8` and nothing else; `±8` splits on `ZMod 2 × ZMod 13` (fibres `18`) into
`±4, ±12`, and these split only evenly into `[−9, 9]`. Controls: the `exists` rows N236
(`SDS(42,18,2,[42])`, `ZMod 2 × Grp [3]`) and N449 (`SDS(54,38,2,[3,18])`, `ZMod 9 × Grp [2]`) with
their own lists are not killed, flat or with weights. Broken certificates are refused: a value
dropped from a list, the root list cut, weaker weights, a wrong `s`, a too short tower, the flat
end one level early (`ZMod 2 × ZMod 13`, where `±8` splits as `12 − 4`).
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.MaTower

open SignedDifferenceSets.MaTower

/-! ### The checks -/

example : rootOk 16 36 13 88 832 [-8, 8] = true := by decide +kernel
example : rootOk 16 36 13 88 832 [8] = false := by decide +kernel
example : splitsOk 2 16 18 256 [-8, 8] [-12, -4, 4, 12] false = true := by decide +kernel
example : splitsOk 2 16 18 256 [-8, 8] [-12, -4, 4] false = false := by decide +kernel
example : splitsOk 2 16 9 256 [-12, -4, 4, 12] [] true = true := by decide +kernel
example : splitsOk 2 16 18 256 [-8, 8] [] true = false := by decide +kernel

/-! ### Controls: rows with a known set are not killed -/

set_option maxRecDepth 100000 in
example : ¬ MaTowerCert.Kills ⟨236, [42], 18, 2⟩ ⟨2, 1, 1, 4, 2, [3], [[1], [1]], [[3], [4]], 10,
    [[2, 6]], none⟩ := by decide +kernel

set_option maxRecDepth 100000 in
example : ¬ MaTowerCert.Kills ⟨236, [42], 18, 2⟩ ⟨2, 1, 1, 4, 2, [3], [[1], [1]], [[3], [4]], 10,
    [[2, 6], [-1, 1, 3, 5]], some ⟨7, 0, 0, 0, 1⟩⟩ := by decide +kernel

set_option maxRecDepth 100000 in
example : ¬ MaTowerCert.Kills ⟨449, [3, 18], 38, 2⟩ ⟨3, 2, 1, 2, 1, [2], [[0, 1], [0, 1]],
    [[0, 10], [0, 9]], 12, [[3, 9], [-3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7], [-3, -2, -1, 0, 1, 2, 3]],
    some ⟨3, 0, 0, 0, 1⟩⟩ := by decide +kernel

/-! ### Broken certificates are refused -/

/-- N61805's certificate (`MaTowerRows.Part01`). -/
def n61805 : MaTowerCert :=
  ⟨2, 2, 6, 8, 4, [13], [[0, 1], [0, 1]], [[0, 13], [0, 40]], 88, [[-8, 8], [-12, -4, 4, 12]], none⟩

/-- N61805's row. -/
def row61805 : Row := ⟨61805, [3, 156], 272, 16⟩

set_option maxRecDepth 100000 in
example : n61805.Kills row61805 := by decide +kernel

set_option maxRecDepth 100000 in
example : ¬ MaTowerCert.Kills row61805 { n61805 with V := [[-8, 8], [-12, -4, 4]] } := by
  decide +kernel

set_option maxRecDepth 100000 in
example : ¬ MaTowerCert.Kills row61805 { n61805 with V := [[8], [-12, -4, 4, 12]] } := by
  decide +kernel

set_option maxRecDepth 100000 in
example : ¬ MaTowerCert.Kills row61805 { n61805 with s := 87 } := by decide +kernel

set_option maxRecDepth 100000 in
example : ¬ MaTowerCert.Kills row61805 { n61805 with V := [[-8, 8]] } := by decide +kernel

set_option maxRecDepth 100000 in
example : ¬ MaTowerCert.Kills row61805 { n61805 with j := 1, V := [[-8, 8]] } := by
  decide +kernel

set_option maxRecDepth 100000 in
example : ¬ MaTowerCert.Kills ⟨11879, [220], 192, 128⟩ ⟨2, 2, 5, 6, 3, [11], [[1], [1]],
    [[33], [12]], 168, [[8, 16], [0, 4, 8], [-4, 0, 2, 4]], some ⟨3, 0, 0, 0, 1⟩⟩ := by
  decide +kernel

end SignedDifferenceSets.Tests.MaTower
