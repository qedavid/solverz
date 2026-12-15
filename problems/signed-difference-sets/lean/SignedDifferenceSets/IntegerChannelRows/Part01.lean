module

public import SignedDifferenceSets.IntegerChannel

/-!
# Integer channels, rows (part 1)

Rows N13219, N25494, N25504: `not_hasSDS_of_channelRow` (B2/B3 of R78) with certificates from
`solver/channelrows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets

namespace IntegerChannelRows

open IntegerChannel

/-- N13219: n = 121, m = 231 = 11 · 21, inertia element t = 85; n > 4 · 21. -/
theorem n13219_not_hasSDS : ¬ HasSDS (ZMod 231) 154 33 :=
  not_hasSDS_of_channelRow (n := 121) (p := 11) (w := 21) (t := 85) (κ := 210)
    (b0 := 3) (R := [(11, 1, 0)]) (Vs := [0])
    (L := [(1, 120, 12), (3, 60, 6), (7, 20, 2), (21, 10, 1)])
    (by decide +kernel)

/-- N25494: n = 121, m = 308 = 11 · 28, inertia element t = 29; n > 4 · 28. -/
theorem n25494_not_hasSDS : ¬ HasSDS (ZMod 308) 187 66 :=
  not_hasSDS_of_channelRow (n := 121) (p := 11) (w := 28) (t := 29) (κ := 56)
    (b0 := 1) (R := [(11, 1, 0)]) (Vs := [0, 77, 154, 231])
    (L := [(1, 120, 12), (2, 60, 6), (4, 60, 6), (7, 20, 2), (14, 10, 1), (28, 10, 1)])
    (by decide +kernel)

/-- N25504: n = 121, m = 308 = 11 · 28, inertia element t = 29; n > 4 · 28. -/
theorem n25504_not_hasSDS : ¬ HasSDS (ZMod 308) 209 88 :=
  not_hasSDS_of_channelRow (n := 121) (p := 11) (w := 28) (t := 29) (κ := 56)
    (b0 := 1) (R := [(11, 1, 0)]) (Vs := [0, 77, 154, 231])
    (L := [(1, 120, 12), (2, 60, 6), (4, 60, 6), (7, 20, 2), (14, 10, 1), (28, 10, 1)])
    (by decide +kernel)

end IntegerChannelRows

end SignedDifferenceSets
