module

public import SignedDifferenceSets.Complement

/-!
# Complement positivity kills, part 0

No SDS for N469, N470, N758, N759, N760, N761, N762, N764, N765, N766, N2013, N3365, N3366:
complement positivity, one certificate (`CompRow`) per row, checked by `decide +kernel`. Generated
by `solver/comprows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.ComplementRows.N469

/-! ### N469: no (54, 52, 16) SDS in [3,3,6]

Open in Gordon's table (`SDS(54,52,16,[3,3,6])`, 2026-11-05).
Complement positivity: `s = 30`, `m = 11` minus points, `μ = 10`, `E` of `e = 1` involutions;
`m (m − 1) = 110 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 106`.
-/

/-- N469: no SDS (54, 52, 16) in `[3,3,6]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 3 × ZMod 3 × ZMod 6) 52 16 :=
  CompRow.not_hasSDS (r := ⟨[3, 3, 6], 52, 16, 30, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N469

namespace SignedDifferenceSets.ComplementRows.N470

/-! ### N470: no (54, 52, 16) SDS in [3,18]

Open in Gordon's table (`SDS(54,52,16,[3,18])`, 2026-11-05).
Complement positivity: `s = 30`, `m = 11` minus points, `μ = 10`, `E` of `e = 1` involutions;
`m (m − 1) = 110 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 106`.
-/

/-- N470: no SDS (54, 52, 16) in `[3,18]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 3 × ZMod 18) 52 16 :=
  CompRow.not_hasSDS (r := ⟨[3, 18], 52, 16, 30, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N470

namespace SignedDifferenceSets.ComplementRows.N758

/-! ### N758: no (64, 58, 42) SDS in [2,2,2,2,4]

Open in Gordon's table (`SDS(64,58,42,[2,2,2,2,4])`, 2026-11-05).
Complement positivity: `s = 52`, `m = 3` minus points, `μ = 2`, `E` of `e = 1` involutions;
`m (m − 1) = 6 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N758: no SDS (64, 58, 42) in `[2,2,2,2,4]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 4) 58 42 :=
  CompRow.not_hasSDS (r := ⟨[2, 2, 2, 2, 4], 58, 42, 52, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N758

namespace SignedDifferenceSets.ComplementRows.N759

/-! ### N759: no (64, 58, 42) SDS in [2,2,2,8]

Open in Gordon's table (`SDS(64,58,42,[2,2,2,8])`, 2026-11-05).
Complement positivity: `s = 52`, `m = 3` minus points, `μ = 2`, `E` of `e = 1` involutions;
`m (m − 1) = 6 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N759: no SDS (64, 58, 42) in `[2,2,2,8]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 8) 58 42 :=
  CompRow.not_hasSDS (r := ⟨[2, 2, 2, 8], 58, 42, 52, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N759

namespace SignedDifferenceSets.ComplementRows.N760

/-! ### N760: no (64, 58, 42) SDS in [2,2,4,4]

Open in Gordon's table (`SDS(64,58,42,[2,2,4,4])`, 2026-11-05).
Complement positivity: `s = 52`, `m = 3` minus points, `μ = 2`, `E` of `e = 1` involutions;
`m (m − 1) = 6 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N760: no SDS (64, 58, 42) in `[2,2,4,4]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 4 × ZMod 4) 58 42 :=
  CompRow.not_hasSDS (r := ⟨[2, 2, 4, 4], 58, 42, 52, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N760

namespace SignedDifferenceSets.ComplementRows.N761

/-! ### N761: no (64, 58, 42) SDS in [2,2,16]

Open in Gordon's table (`SDS(64,58,42,[2,2,16])`, 2026-11-05).
Complement positivity: `s = 52`, `m = 3` minus points, `μ = 2`, `E` of `e = 1` involutions;
`m (m − 1) = 6 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N761: no SDS (64, 58, 42) in `[2,2,16]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 2 × ZMod 2 × ZMod 16) 58 42 :=
  CompRow.not_hasSDS (r := ⟨[2, 2, 16], 58, 42, 52, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N761

namespace SignedDifferenceSets.ComplementRows.N762

/-! ### N762: no (64, 58, 42) SDS in [2,4,8]

Open in Gordon's table (`SDS(64,58,42,[2,4,8])`, 2026-11-05).
Complement positivity: `s = 52`, `m = 3` minus points, `μ = 2`, `E` of `e = 1` involutions;
`m (m − 1) = 6 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N762: no SDS (64, 58, 42) in `[2,4,8]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 2 × ZMod 4 × ZMod 8) 58 42 :=
  CompRow.not_hasSDS (r := ⟨[2, 4, 8], 58, 42, 52, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N762

namespace SignedDifferenceSets.ComplementRows.N764

/-! ### N764: no (64, 58, 42) SDS in [4,4,4]

Open in Gordon's table (`SDS(64,58,42,[4,4,4])`, 2026-11-05).
Complement positivity: `s = 52`, `m = 3` minus points, `μ = 2`, `E` of `e = 1` involutions;
`m (m − 1) = 6 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N764: no SDS (64, 58, 42) in `[4,4,4]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 4 × ZMod 4 × ZMod 4) 58 42 :=
  CompRow.not_hasSDS (r := ⟨[4, 4, 4], 58, 42, 52, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N764

namespace SignedDifferenceSets.ComplementRows.N765

/-! ### N765: no (64, 58, 42) SDS in [4,16]

Open in Gordon's table (`SDS(64,58,42,[4,16])`, 2026-11-05).
Complement positivity: `s = 52`, `m = 3` minus points, `μ = 2`, `E` of `e = 1` involutions;
`m (m − 1) = 6 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N765: no SDS (64, 58, 42) in `[4,16]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 4 × ZMod 16) 58 42 :=
  CompRow.not_hasSDS (r := ⟨[4, 16], 58, 42, 52, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N765

namespace SignedDifferenceSets.ComplementRows.N766

/-! ### N766: no (64, 58, 42) SDS in [8,8]

Open in Gordon's table (`SDS(64,58,42,[8,8])`, 2026-11-05).
Complement positivity: `s = 52`, `m = 3` minus points, `μ = 2`, `E` of `e = 1` involutions;
`m (m − 1) = 6 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N766: no SDS (64, 58, 42) in `[8,8]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 8 × ZMod 8) 58 42 :=
  CompRow.not_hasSDS (r := ⟨[8, 8], 58, 42, 52, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N766

namespace SignedDifferenceSets.ComplementRows.N2013

/-! ### N2013: no (99, 98, 31) SDS in [3,33]

Open in Gordon's table (`SDS(99,98,31,[3,33])`, 2026-11-05).
Complement positivity: `s = 56`, `m = 21` minus points, `μ = 18`, `E` of `e = 1` involutions;
`m (m − 1) = 420 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 392`.
-/

/-- N2013: no SDS (99, 98, 31) in `[3,33]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 3 × ZMod 33) 98 31 :=
  CompRow.not_hasSDS (r := ⟨[3, 33], 98, 31, 56, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N2013

namespace SignedDifferenceSets.ComplementRows.N3365

/-! ### N3365: no (125, 113, 88) SDS in [5,5,5]

Open in Gordon's table (`SDS(125,113,88,[5,5,5])`, 2026-11-05).
Complement positivity: `s = 105`, `m = 4` minus points, `μ = 3`, `E` of `e = 1` involutions;
`m (m − 1) = 12 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N3365: no SDS (125, 113, 88) in `[5,5,5]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 5 × ZMod 5 × ZMod 5) 113 88 :=
  CompRow.not_hasSDS (r := ⟨[5, 5, 5], 113, 88, 105, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N3365

namespace SignedDifferenceSets.ComplementRows.N3366

/-! ### N3366: no (125, 113, 88) SDS in [5,25]

Open in Gordon's table (`SDS(125,113,88,[5,25])`, 2026-11-05).
Complement positivity: `s = 105`, `m = 4` minus points, `μ = 3`, `E` of `e = 1` involutions;
`m (m − 1) = 12 > (v − e) ⌊μ/4⌋ + (e − 1) 2⌊μ/8⌋ = 0`.
-/

/-- N3366: no SDS (125, 113, 88) in `[5,25]`. -/
theorem not_hasSDS :
    ¬ HasSDS (ZMod 5 × ZMod 25) 113 88 :=
  CompRow.not_hasSDS (r := ⟨[5, 25], 113, 88, 105, 0, []⟩)
    (by decide +kernel) _

end SignedDifferenceSets.ComplementRows.N3366
