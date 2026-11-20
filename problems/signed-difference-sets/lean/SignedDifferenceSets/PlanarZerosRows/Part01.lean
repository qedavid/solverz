module

public import SignedDifferenceSets.PlanarZeros

/-!
# Planar zeros (PZ) kills, part 01

No SDS for N32168, N32169, N32171: one certificate per row, checked by `decide +kernel`. Generated
by `solver/wilbrinkrows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.PlanarZerosRows.N32168

/-- N32168: no SDS (343, 324, 128) in `[7,7,7]`: `d = 19`, `d (d − 1) = v − 1`,
`2 ≡ 2^1`, `2 ≡ 3^2` on every factor for the primes of `d − 1 = 18`; `x ↦ 2^1 x` has order 3. -/
theorem not_hasSDS : ¬ HasSDS (ZMod 7 × ZMod 7 × ZMod 7) 324 128 :=
  not_hasSDS_of_pzRow (ms := [7, 7, 7]) (j := 1) (b := 1) (by decide +kernel) _

end SignedDifferenceSets.PlanarZerosRows.N32168

namespace SignedDifferenceSets.PlanarZerosRows.N32169

/-- N32169: no SDS (343, 324, 128) in `[7,49]`: `d = 19`, `d (d − 1) = v − 1`,
`2 ≡ 2^1`, `2 ≡ 3^26` on every factor for the primes of `d − 1 = 18`; `x ↦ 2^7 x` has order 3. -/
theorem not_hasSDS : ¬ HasSDS (ZMod 7 × ZMod 49) 324 128 :=
  not_hasSDS_of_pzRow (ms := [7, 49]) (j := 7) (b := 22) (by decide +kernel) _

end SignedDifferenceSets.PlanarZerosRows.N32169

namespace SignedDifferenceSets.PlanarZerosRows.N32171

/-- N32171: no SDS (343, 324, 176) in `[7,7,7]`: `d = 19`, `d (d − 1) = v − 1`,
`2 ≡ 2^1`, `2 ≡ 3^2` on every factor for the primes of `d − 1 = 18`; `x ↦ 2^1 x` has order 3. -/
theorem not_hasSDS : ¬ HasSDS (ZMod 7 × ZMod 7 × ZMod 7) 324 176 :=
  not_hasSDS_of_pzRow (ms := [7, 7, 7]) (j := 1) (b := 1) (by decide +kernel) _

end SignedDifferenceSets.PlanarZerosRows.N32171
